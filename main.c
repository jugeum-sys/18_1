#define _CRT_SECURE_NO_WARNINGS   
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define MAX_NAME  32
#define MAX_LINE  256
#define EMPTY     (-1)        /* 빈 슬롯 표시 */

#define DIVISION    0
#define MID_SQUARE  1
#define FOLDING     2

typedef struct {
    int  id;
    char name[MAX_NAME];
    char gender;
    int  korean, english, math, total;
} Student;

typedef struct {
    int  m, s, cap;          /* 버킷 수, 버킷당 슬롯 수, 전체 용량(m*s) */
    int  method;             /* 해시 함수 종류 */
    int* slot;               /* 슬롯마다 학생 번호(배열 인덱스), 비었으면 EMPTY */
    int  collisions;         /* 삽입 중 충돌 횟수 합 */
    int  maxProbe;           /* 최대 탐사 길이 */
} HashTable;

static const char* METHOD_NAME[3] = { "Division", "Mid-Square", "Folding" };

/* 최적화로 반복문이 통째로 사라지지 않게 결과를 여기에 쓴다 */
static volatile int g_sink = 0;

/* ================= 직접 만든 보조 함수 ================= */

static void name_copy(char* dst, const char* src)
{
    int i = 0;
    while (src[i] != '\0' && i < MAX_NAME - 1) { dst[i] = src[i]; i++; }
    dst[i] = '\0';
}

/* 난수 (rand() 대신 선형 합동법) */
static unsigned long rngState = 20261206UL;
static int rng_next(int bound)
{
    rngState = rngState * 1103515245UL + 12345UL;
    return (int)((rngState >> 16) % (unsigned long)bound);
}

/* x의 자릿수 (0은 1자리) */
static int digits_of(long long x)
{
    int d = 1;
    while (x >= 10) { x /= 10; d++; }
    return d;
}

/* 10의 k제곱 */
static long long pow10_of(int k)
{
    long long p = 1;
    while (k-- > 0) p *= 10;
    return p;
}

static int is_prime(int x)
{
    int d;
    if (x < 2) return 0;
    for (d = 2; d * d <= x; d++) if (x % d == 0) return 0;
    return 1;
}

/* ================= CSV 읽기 ================= */

static void parse_line(char* line, Student* s)
{
    int i = 0, f, v, k;
    char* start;
    for (f = 0; f < 6; f++) {
        start = &line[i];
        while (line[i] != '\0' && line[i] != ',' && line[i] != '\n' && line[i] != '\r') i++;
        if (line[i] == ',') { line[i] = '\0'; i++; }
        else { line[i] = '\0'; }

        if (f == 1)      name_copy(s->name, start);
        else if (f == 2) s->gender = start[0];
        else {
            v = 0;
            for (k = 0; start[k] >= '0' && start[k] <= '9'; k++) v = v * 10 + (start[k] - '0');
            if (f == 0) s->id = v;
            else if (f == 3) s->korean = v;
            else if (f == 4) s->english = v;
            else s->math = v;
        }
    }
    s->total = s->korean + s->english + s->math;
}

static int read_csv(const char* path, Student** out)
{
    FILE* fp; char line[MAX_LINE]; Student* arr; int n = 0, cap = 128;

    fp = fopen(path, "r");
    if (fp == NULL) return -1;
    arr = (Student*)malloc(sizeof(Student) * cap);
    if (arr == NULL) { fclose(fp); return -1; }
    if (fgets(line, MAX_LINE, fp) == NULL) { fclose(fp); free(arr); return -1; }   /* 머리글 */

    while (fgets(line, MAX_LINE, fp) != NULL) {
        if (line[0] == '\n' || line[0] == '\r' || line[0] == '\0') continue;
        if (n >= cap) {
            Student* big = (Student*)malloc(sizeof(Student) * cap * 2);
            int t;
            if (big == NULL) { fclose(fp); free(arr); return -1; }
            for (t = 0; t < n; t++) big[t] = arr[t];
            free(arr); arr = big; cap *= 2;
        }
        parse_line(line, &arr[n]);
        n++;
    }
    fclose(fp);
    *out = arr;
    return n;
}

/* ================= 해시 함수 3가지 ================= */
/*
 * 중간 제곱법과 폴딩법은 "버킷 번호의 자릿수(k)"만큼 숫자를 떼어 쓴다.
 * m = 101이면 버킷 번호가 0~100이라 k = 3자리.
 */

 /* 제산법 : 학번을 m으로 나눈 나머지 */
static int hash_division(int id, int m)
{
    return id % m;
}

/* 중간 제곱법 : 학번을 제곱해서 가운데 k자리를 꺼낸 뒤 m으로 나눈 나머지
 *   예) 123214^2 = 15181689796 (11자리), k = 3
 *       오른쪽 (11-3)/2 = 4자리 버림 -> 1518168
 *       남은 수의 끝 3자리          -> 168
 *       168 mod 101                 -> 67                        */
static int hash_mid_square(int id, int m)
{
    long long sq = (long long)id * id;
    int d = digits_of(sq);
    int k = digits_of(m - 1);
    int drop = (d - k) / 2;
    long long mid;

    if (drop < 0) drop = 0;
    mid = (sq / pow10_of(drop)) % pow10_of(k);
    return (int)(mid % m);
}

/* 폴딩법(이동 폴딩) : 학번을 오른쪽부터 k자리씩 잘라 모두 더한 뒤 m으로 나눈 나머지
 *   예) 123214, k = 3  ->  123 + 214 = 337  ->  337 mod 101 = 34   */
static int hash_folding(int id, int m)
{
    int k = digits_of(m - 1);
    long long unit = pow10_of(k);
    long long sum = 0, x = id;

    while (x > 0) {
        sum += x % unit;
        x /= unit;
    }
    return (int)(sum % m);
}

static int hash_value(int method, int id, int m)
{
    if (method == MID_SQUARE) return hash_mid_square(id, m);
    if (method == FOLDING)    return hash_folding(id, m);
    return hash_division(id, m);
}

/* ================= 해시 테이블 ================= */

static int ht_create(HashTable* ht, int m, int s, int method)
{
    int i;
    ht->m = m; ht->s = s; ht->cap = m * s; ht->method = method;
    ht->collisions = 0; ht->maxProbe = 0;
    ht->slot = (int*)malloc(sizeof(int) * ht->cap);
    if (ht->slot == NULL) return 0;
    for (i = 0; i < ht->cap; i++) ht->slot[i] = EMPTY;
    return 1;
}

static void ht_destroy(HashTable* ht)
{
    free(ht->slot);
    ht->slot = NULL;
}

/* 학생 번호 who를 삽입한다. 테이블이 가득 차면 0을 돌려준다. */
static int ht_insert(HashTable* ht, const Student* stu, int who)
{
    int pos = hash_value(ht->method, stu[who].id, ht->m) * ht->s;   /* 버킷의 첫 슬롯 */
    int probe = 1;                                                   /* 확인한 슬롯 수 */

    while (ht->slot[pos] != EMPTY) {
        ht->collisions++;                     /* 다른 키가 있는 슬롯을 만남 */
        if (probe == ht->cap) return 0;       /* 한 바퀴 다 돌았음 = 가득 참 */
        pos++;
        if (pos == ht->cap) pos = 0;          /* 끝에 닿으면 처음으로 */
        probe++;
    }
    ht->slot[pos] = who;
    if (probe > ht->maxProbe) ht->maxProbe = probe;
    return 1;
}

/* 파일 순서대로 n명을 모두 삽입 */
static int ht_build(HashTable* ht, const Student* stu, int n)
{
    int i;
    for (i = 0; i < n; i++)
        if (!ht_insert(ht, stu, i)) return 0;
    return 1;
}

/* 학번 key를 찾는다. 찾으면 학생 번호, 없으면 -1. *probe에 확인한 슬롯 수 */
static int ht_search(const HashTable* ht, const Student* stu, int key, int* probe)
{
    int pos = hash_value(ht->method, key, ht->m) * ht->s;
    int cnt = 0;

    while (cnt < ht->cap) {
        int who = ht->slot[pos];
        cnt++;
        if (who == EMPTY) break;                         /* 빈 슬롯 = 이 키는 없음 */
        if (stu[who].id == key) { *probe = cnt; return who; }
        pos++;
        if (pos == ht->cap) pos = 0;
    }
    *probe = cnt;
    return -1;
}

/* 삽입 없이 해시 값만 세어 버킷별 키 개수를 구한다 (키 값 밀도) */
static void bucket_counts(int method, int m, const Student* stu, int n, int* cnt)
{
    int i;
    for (i = 0; i < m; i++) cnt[i] = 0;
    for (i = 0; i < n; i++) cnt[hash_value(method, stu[i].id, m)]++;
}

/* m, s, 해시 함수를 정해 n명을 넣었을 때의 충돌 횟수 (실패하면 -1) */
static int collisions_of(const Student* stu, int n, int m, int s, int method)
{
    HashTable ht;
    int c = -1;
    if (!ht_create(&ht, m, s, method)) return -1;
    if (ht_build(&ht, stu, n)) c = ht.collisions;
    ht_destroy(&ht);
    return c;
}

/* ================= 이진 탐색 (학번 오름차순 배열) ================= */

/* 삽입 정렬로 학번 오름차순 (100명이라 충분) */
static void sort_by_id(Student* a, int n)
{
    int i, j;
    for (i = 1; i < n; i++) {
        Student t = a[i];
        for (j = i - 1; j >= 0 && a[j].id > t.id; j--) a[j + 1] = a[j];
        a[j + 1] = t;
    }
}

/* 찾으면 위치, 없으면 -1. *cmp에 키 비교 횟수 */
static int binary_search(const Student* a, int n, int key, int* cmp)
{
    int lo = 0, hi = n - 1, mid, c = 0;
    while (lo <= hi) {
        mid = lo + (hi - lo) / 2;
        c++;
        if (a[mid].id == key) { *cmp = c; return mid; }
        if (a[mid].id < key) lo = mid + 1;
        else                 hi = mid - 1;
    }
    *cmp = c;
    return -1;
}

/* ================= 출력 도우미 ================= */

static void print_student(const Student* p)
{
    printf("  학번 %d  이름 %-10s  국어 %2d  영어 %2d  수학 %2d  총점 %3d\n",
        p->id, p->name, p->korean, p->english, p->math, p->total);
}

static void print_exp1_row(int m, int s, int coll)
{
    printf("%-5d %-5d %6d %14d\n", m, s, m * s, coll);
}

/* ================= main ================= */

int main(int argc, char** argv)
{
    const char* path = (argc > 1) ? argv[1] : "dataset_id_ascending100_sampled.csv";
    Student* stu = NULL, * sorted = NULL, * tmp = NULL;
    HashTable ht[3];
    int n, i, r, k, method;

    /* 실험 설정 */
    const int M_PRIME = 101, M_NONPRIME = 100, S = 2;   /* 실험 1 */
    const int M2 = 101, S2 = 2;                         /* 실험 2, 3 (실험 1의 소수 테이블과 같음) */
    const int K = 10000000;                             /* 실험 3 : 반복 검색 횟수 */

    /* ---------- 데이터 준비 ---------- */
    n = read_csv(path, &stu);
    if (n <= 0) { printf("CSV 파일을 읽을 수 없습니다: %s\n", path); return 1; }

    printf("Data File : %s\n", path);
    printf("Students  : %d명 (파일 순서대로 삽입)\n", n);

    /* ================= 실험 1 ================= */
    printf("\n[Experiment 1] Prime vs Non-Prime   (Division : H(id) = id mod m)\n\n");
    printf("m     s     Capacity     Collisions\n");
    printf("-----------------------------------\n");
    print_exp1_row(M_PRIME, S, collisions_of(stu, n, M_PRIME, S, DIVISION));
    print_exp1_row(M_NONPRIME, S, collisions_of(stu, n, M_NONPRIME, S, DIVISION));

    /* [참고 1] m을 조금씩 바꿔 보기 : 소수 여부보다 우연에 따른 흔들림이 큰지 확인 */
    printf("\n[참고 1] m을 97~103으로 바꿔 본 결과 (s = %d, P = 소수)\n", S);
    printf("m          ");
    for (k = 97; k <= 103; k++) {
        if (is_prime(k)) printf("%4d(P)", k); else printf("%7d", k);
    }
    printf("\nCollisions ");
    for (k = 97; k <= 103; k++) printf("%7d", collisions_of(stu, n, k, S, DIVISION));
    printf("\n");

    /* [참고 2] 키에 규칙이 있는 경우 : 학번 x 10 (끝자리가 모두 0) */
    tmp = (Student*)malloc(sizeof(Student) * n);
    if (tmp == NULL) { free(stu); return 1; }
    for (i = 0; i < n; i++) { tmp[i] = stu[i]; tmp[i].id = stu[i].id * 10; }
    printf("\n[참고 2] 끝자리가 모두 0인 키 (학번 x 10)\n");
    printf("m     s     Capacity     Collisions\n");
    printf("-----------------------------------\n");
    print_exp1_row(M_PRIME, S, collisions_of(tmp, n, M_PRIME, S, DIVISION));
    print_exp1_row(M_NONPRIME, S, collisions_of(tmp, n, M_NONPRIME, S, DIVISION));
    free(tmp);

    /* ================= 실험 2 ================= */
    for (method = 0; method < 3; method++) {
        if (!ht_create(&ht[method], M2, S2, method) || !ht_build(&ht[method], stu, n)) {
            printf("해시 테이블을 만들 수 없습니다.\n");
            return 1;
        }
    }

    printf("\n[Experiment 2] Hash Functions   (m = %d, s = %d, Capacity = %d)\n\n", M2, S2, M2 * S2);
    printf("Method       Collisions    Max Probe Length\n");
    printf("--------------------------------------------\n");
    for (method = 0; method < 3; method++)
        printf("%-12s %8d %15d\n", METHOD_NAME[method], ht[method].collisions, ht[method].maxProbe);

    /* 버킷별 해시 키 개수 */
    {
        int* cnt[3], hist[3][6], used[3], most[3], b, c;

        for (method = 0; method < 3; method++) {
            cnt[method] = (int*)malloc(sizeof(int) * M2);
            if (cnt[method] == NULL) return 1;
            bucket_counts(method, M2, stu, n, cnt[method]);
            for (c = 0; c < 6; c++) hist[method][c] = 0;
            used[method] = 0; most[method] = 0;
            for (b = 0; b < M2; b++) {
                c = cnt[method][b];
                hist[method][c < 5 ? c : 5]++;
                if (c > 0) used[method]++;
                if (c > most[method]) most[method] = c;
            }
        }

        printf("\nBucket key distribution (버킷별 해시 키 개수, 왼쪽부터 버킷 번호 순)\n\n");
        printf("Bucket    %-22s%-22s%s\n", "Division", "Mid-Square", "Folding");
        for (b = 0; b < M2; b += 10) {
            int end = (b + 9 < M2 - 1) ? b + 9 : M2 - 1;
            if (end > b) printf("%03d-%03d   ", b, end); else printf("%03d       ", b);
            for (method = 0; method < 3; method++) {
                int w = 0;
                for (k = b; k <= end; k++) { printf("%d ", cnt[method][k]); w += 2; }
                while (w < 22) { printf(" "); w++; }
            }
            printf("\n");
        }

        printf("\nKeys/Bucket     Division   Mid-Square   Folding\n");
        printf("-------------------------------------------------\n");
        for (c = 0; c < 6; c++) {
            if (c == 0)      printf("0 (empty)    ");
            else if (c == 5) printf("5 or more    ");
            else             printf("%-13d", c);
            printf("%10d %12d %9d\n", hist[0][c], hist[1][c], hist[2][c]);
        }
        printf("-------------------------------------------------\n");
        printf("Used Buckets %10d %12d %9d\n", used[0], used[1], used[2]);
        printf("Max Keys     %10d %12d %9d\n", most[0], most[1], most[2]);

        for (method = 0; method < 3; method++) free(cnt[method]);
    }

    /* ================= 실험 3 ================= */
    /* 이진 탐색용 배열 : 복사 후 학번 오름차순 정렬 (측정에서 제외) */
    sorted = (Student*)malloc(sizeof(Student) * n);
    if (sorted == NULL) return 1;
    for (i = 0; i < n; i++) sorted[i] = stu[i];
    sort_by_id(sorted, n);

    /* 두 방법이 100명 모두를 똑같이 찾는지 먼저 확인 */
    {
        int bad = 0, p, c, h, b;
        for (i = 0; i < n; i++) {
            h = ht_search(&ht[DIVISION], stu, stu[i].id, &p);
            b = binary_search(sorted, n, stu[i].id, &c);
            if (h < 0 || b < 0 || stu[h].id != sorted[b].id) bad++;
        }
        if (ht_search(&ht[DIVISION], stu, 100000, &p) >= 0) bad++;      /* 없는 학번 */
        if (binary_search(sorted, n, 100000, &c) >= 0) bad++;
        if (bad != 0) { printf("[오류] 검색 결과 불일치 %d건\n", bad); return 1; }
    }

    {
        int key, h, b, p = 0, c = 0;
        clock_t t0, t1;
        double tHash, tBin;
        volatile int vkey;

        rngState = (unsigned long)time(NULL);            /* 실행할 때마다 다른 학생 */
        key = stu[rng_next(n)].id;
        vkey = key;

        h = ht_search(&ht[DIVISION], stu, key, &p);
        b = binary_search(sorted, n, key, &c);

        printf("\n[Experiment 3] Search Performance   (Hash : Division, m = %d, s = %d)\n\n", M2, S2);
        printf("Search Key : %d\n", key);
        print_student(&stu[h]);
        printf("  Hash Search   : 슬롯 %d개 확인\n", p);
        printf("  Binary Search : 키 비교 %d회 (위치 %d / %d)\n", c, b, n);

        t0 = clock();
        for (r = 0; r < K; r++) g_sink = ht_search(&ht[DIVISION], stu, vkey, &p);
        t1 = clock();
        tHash = (double)(t1 - t0) * 1000.0 / CLOCKS_PER_SEC;

        t0 = clock();
        for (r = 0; r < K; r++) g_sink = binary_search(sorted, n, vkey, &c);
        t1 = clock();
        tBin = (double)(t1 - t0) * 1000.0 / CLOCKS_PER_SEC;

        printf("\nSearches : %d\n\n", K);
        printf("Method           Total Time(ms)   Average Time(ns)\n");
        printf("----------------------------------------------------\n");
        printf("Hash Search      %12.1f %18.2f\n", tHash, tHash * 1e6 / K);
        printf("Binary Search    %12.1f %18.2f\n", tBin, tBin * 1e6 / K);
    }

    /* [참고] 한 명이 아니라 100명 전부를 섞인 순서로 고르게 검색 */
    {
        int* order = (int*)malloc(sizeof(int) * n);
        int rep = K / n, j, t, p = 0, c = 0;
        long long sumP = 0, sumC = 0;
        clock_t t0, t1;
        double tHash, tBin;

        if (order == NULL) return 1;
        rngState = 20261206UL;                           /* 순서는 항상 같게 */
        for (i = 0; i < n; i++) order[i] = stu[i].id;
        for (i = n - 1; i > 0; i--) { j = rng_next(i + 1); t = order[i]; order[i] = order[j]; order[j] = t; }

        for (i = 0; i < n; i++) {
            ht_search(&ht[DIVISION], stu, order[i], &p);   sumP += p;
            binary_search(sorted, n, order[i], &c);         sumC += c;
        }

        t0 = clock();
        for (r = 0; r < rep; r++) for (i = 0; i < n; i++) g_sink = ht_search(&ht[DIVISION], stu, order[i], &p);
        t1 = clock();
        tHash = (double)(t1 - t0) * 1000.0 / CLOCKS_PER_SEC;

        t0 = clock();
        for (r = 0; r < rep; r++) for (i = 0; i < n; i++) g_sink = binary_search(sorted, n, order[i], &c);
        t1 = clock();
        tBin = (double)(t1 - t0) * 1000.0 / CLOCKS_PER_SEC;

        printf("\n[참고] 100명 전부를 섞인 순서로 검색 (%d명 x %d회 = %d회)\n\n", n, rep, n * rep);
        printf("Method           Avg.Probe/Cmp   Total Time(ms)   Average Time(ns)\n");
        printf("--------------------------------------------------------------------\n");
        printf("Hash Search      %10.2f %16.1f %18.2f\n", (double)sumP / n, tHash, tHash * 1e6 / ((double)n * rep));
        printf("Binary Search    %10.2f %16.1f %18.2f\n", (double)sumC / n, tBin, tBin * 1e6 / ((double)n * rep));
        free(order);
    }

    for (method = 0; method < 3; method++) ht_destroy(&ht[method]);
    free(sorted);
    free(stu);
    return 0;
}