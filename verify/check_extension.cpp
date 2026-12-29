/* Check that graph/r1212_1666.graph has no monochromatic K_12, using that its first 1596 vertices are M(797).
 *
 * usage: check_extension GRAPH [--flip X Y]      (--flip recolours one pair first; a control)
 *
 * GRAPH has 1666 lines of 1666 characters; character w of line v is 1 if vw is red and 0 if it is blue.
 * The program checks that the graph is symmetric and that the vertices 0..1595 induce exactly M(797), which has no
 * monochromatic K_11 (verify/check_m797.py; a Lean proof is in lean/RamseyIncrement/R1212).
 *
 * The argument.  Give every new vertex w (1596..1665) a type: a vertex p(w) of M(797), or "constant".  Any choice of the
 * types is allowed; the program takes the vertex of M(797) whose colours agree best with those of w, or "constant" if one
 * colour towards all of M(797) agrees better.  For an old vertex v let p(v) = v.  Fix a colour c.  A pair xy of colour c,
 * both not constant, is a defect if p(x) = p(y) or if p(x)p(y) does not have colour c in M(797).
 *
 * Let Q be a clique of colour c, with C the set of its constant vertices, and let I be a subset of Q \ C without a
 * defect.  Then p maps I one-to-one onto a clique of colour c in M(797), so |I| <= 10.  If |Q| = 12, then at least
 * 2 - |C| vertices have to be removed from Q \ C to destroy all defects, so Q contains one of
 *     W1  two constant vertices,
 *     W2  a constant vertex and a defect,
 *     W3  three vertices with three defects,
 *     W4  two disjoint defects.
 * (A graph whose edges cannot be destroyed by removing one vertex has a triangle or two disjoint edges.)
 * For each such set W of colour c the program searches the common c-neighbourhood of W completely for a clique of
 * 12 - |W| vertices.  If none is found, there is no monochromatic K_12.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;

static const int N = 1666, OLD = 1596, Q = 797, WORDS = (N + 63) / 64;
typedef array<uint64_t, WORDS> Set;
static void add(Set &s, int i) { s[i >> 6] |= 1ULL << (i & 63); }
static bool has(const Set &s, int i) { return s[i >> 6] >> (i & 63) & 1; }
static int size(const Set &s) { int n = 0; for (uint64_t w : s) n += __builtin_popcountll(w); return n; }
static Set meet(const Set &a, const Set &b) { Set r; for (int k = 0; k < WORDS; k++) r[k] = a[k] & b[k]; return r; }

static vector<vector<char>> colour(N, vector<char>(N));
static bool M[OLD][OLD];                     // M(797): true = red
static vector<Set> near[2];                  // near[c][v]: the neighbours of v in colour c
static vector<int> found;
static long long nodes = 0;

// Is there a clique of colour c with `need` vertices inside P?
static bool clique(Set P, int need, int c) {
    nodes++;
    if (need == 0) return true;
    if (size(P) < need) return false;
    for (int k = 0; k < WORDS; k++)
        while (P[k]) {
            int v = (k << 6) + __builtin_ctzll(P[k]);
            P[k] &= P[k] - 1;
            if (size(P) + 1 < need) return false;
            found.push_back(v);
            if (clique(meet(P, near[c][v]), need - 1, c)) return true;
            found.pop_back();
        }
    return false;
}

static int refuse(const char *why) { printf("CHECK: FAIL\n%s\n", why); return 1; }

int main(int argc, char **argv) {
    if (argc != 2 && !(argc == 5 && string(argv[2]) == "--flip")) { fprintf(stderr, "usage: check_extension GRAPH [--flip X Y]\n"); return 2; }
    ifstream in(argv[1]);
    string line;
    vector<string> rows;
    while (getline(in, line)) if (!line.empty()) rows.push_back(line);
    if ((int)rows.size() != N) return refuse("the graph does not have 1666 lines");
    for (int i = 0; i < N; i++) {
        if ((int)rows[i].size() != N) return refuse("a line does not have 1666 characters");
        for (int j = 0; j < N; j++) {
            if (rows[i][j] != '0' && rows[i][j] != '1') return refuse("a character is not 0 or 1");
            colour[i][j] = rows[i][j] - '0';
        }
    }
    if (argc == 5) { int x = atoi(argv[3]), y = atoi(argv[4]); if (x < 0 || y < 0 || x >= N || y >= N || x == y) return 2; colour[x][y] ^= 1; colour[y][x] ^= 1; }
    for (int i = 0; i < N; i++) {
        if (colour[i][i]) return refuse("the diagonal is not 0");
        for (int j = 0; j < i; j++) if (colour[i][j] != colour[j][i]) return refuse("the matrix is not symmetric");
    }
    for (int c = 0; c < 2; c++) {
        near[c].assign(N, Set{});
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (i != j && colour[i][j] == c) add(near[c][i], j);
    }

    // M(797): A_x = x, B_x = 797 + x, a = 1594, b = 1595
    vector<char> square(Q, 0);
    for (int x = 1; x < Q; x++) square[x * x % Q] = 1;
    long long differ = 0;
    for (int i = 0; i < OLD; i++)
        for (int j = 0; j < OLD; j++) {
            int u = min(i, j), v = max(i, j);
            bool red;
            if (i == j) red = false;
            else if (v >= 2 * Q) red = u < 2 * Q && (u < Q) == (v == 2 * Q);
            else { int d = ((u % Q - v % Q) % Q + Q) % Q; red = d != 0 && (bool)square[d] == ((u < Q) == (v < Q)); }
            M[i][j] = red;
            differ += i != j && (bool)colour[i][j] != red;
        }
    if (differ) return refuse("the vertices 0 to 1595 do not induce M(797)");

    // the types of the new vertices
    vector<int> type(N);
    vector<char> constant(N, 0);
    int copies = 0, constants[2] = {0, 0};
    long long exceptions = 0;
    for (int v = 0; v < OLD; v++) type[v] = v;
    for (int w = OLD; w < N; w++) {
        int best = N, red = 0;
        for (int p = 0; p < OLD; p++) {
            int d = 0;
            for (int v = 0; v < OLD; v++) d += v != p && (bool)colour[w][v] != M[p][v];
            if (d < best) { best = d; type[w] = p; }
        }
        for (int v = 0; v < OLD; v++) red += colour[w][v];
        int other = min(red, OLD - red);
        if (other < best) { constant[w] = 1; constants[red > OLD - red]++; exceptions += other; }
        else { copies++; exceptions += best; }
    }
    printf("vertices 0 to 1595 are M(797); new vertices: %d copies, %d constant red, %d constant blue; "
           "%lld pairs between old and new vertices differ from the types\n", copies, constants[1], constants[0], exceptions);

    bool bad = false;
    for (int c = 1; c >= 0 && !bad; c--) {
        vector<Set> defect(N, Set{});
        vector<pair<int, int>> E;
        for (int x = 0; x < N; x++)
            for (int y = max(x + 1, OLD); y < N; y++)              // two old vertices never form a defect
                if (!constant[x] && !constant[y] && colour[x][y] == c && (type[x] == type[y] || M[type[x]][type[y]] != (bool)c)) {
                    add(defect[x], y); add(defect[y], x); E.push_back({x, y});
                }
        long long count[5] = {0, 0, 0, 0, 0}, before = nodes;
        auto extends = [&](vector<int> W, int kind) {
            count[kind]++;
            Set P = near[c][W[0]];
            for (int v : W) P = meet(P, near[c][v]);
            found.clear();
            if (!clique(P, 12 - (int)W.size(), c)) return false;
            printf("%s K_12:", c ? "red" : "blue");
            for (int v : W) printf(" %d", v);
            for (int v : found) printf(" %d", v);
            printf("\n");
            return true;
        };
        vector<int> C;
        for (int v = OLD; v < N; v++) if (constant[v]) C.push_back(v);
        for (size_t i = 0; i < C.size() && !bad; i++)
            for (size_t j = i + 1; j < C.size() && !bad; j++)
                if (colour[C[i]][C[j]] == c) bad = extends({C[i], C[j]}, 1);
        for (size_t i = 0; i < C.size() && !bad; i++)
            for (size_t j = 0; j < E.size() && !bad; j++)
                if (colour[C[i]][E[j].first] == c && colour[C[i]][E[j].second] == c) bad = extends({C[i], E[j].first, E[j].second}, 2);
        for (size_t i = 0; i < E.size() && !bad; i++) {
            Set Z = meet(defect[E[i].first], defect[E[i].second]);
            for (int z = E[i].second + 1; z < N && !bad; z++) if (has(Z, z)) bad = extends({E[i].first, E[i].second, z}, 3);
        }
        for (size_t i = 0; i < E.size() && !bad; i++)
            for (size_t j = i + 1; j < E.size() && !bad; j++) {
                int x = E[i].first, y = E[i].second, z = E[j].first, t = E[j].second;
                if (x == z || x == t || y == z || y == t) continue;
                if (colour[x][z] == c && colour[x][t] == c && colour[y][z] == c && colour[y][t] == c) bad = extends({x, y, z, t}, 4);
            }
        printf("%s: %zu defects; sets W1 to W4: %lld, %lld, %lld, %lld; %lld search nodes; %s\n", c ? "red" : "blue", E.size(),
               count[1], count[2], count[3], count[4], nodes - before, bad ? "a K_12 exists" : "none extends to a K_12");
    }
    if (bad) { printf("CHECK: FAIL\n"); return 1; }
    printf("RESULT: no monochromatic K_12\nCHECK: PASS\n");
    return 0;
}
