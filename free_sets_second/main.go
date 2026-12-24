// Free sets at the profile of Table 1 (Proposition 5.8, Tables 2 and 3, Figure 2) and at the profile with 55
// voters of Lemma 7.1. Voters are kept one by one, and whether a set of candidates is funded is decided by a
// maximum matching of voters to candidates (alternating paths).
//
// usage, from the folder with the subfolder data: free_sets_second 35|55 [control|control-list]
//
//	control       one voter with a ballot of two candidates or more loses r0; the claims must fail
//	control-list  (55 only) every committee of the list gets the last ballot of the list; the list must fail
package main

import (
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"strings"
)

type set = uint32

var names = strings.Fields("r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 x1 x2 y0 y1")

const allR = set(1<<13 - 1)

func parse(s string) set {
	var r set
next:
	for _, w := range strings.Fields(s) {
		for i, n := range names {
			if n == w {
				r |= 1 << i
				continue next
			}
		}
		panic("unknown candidate " + w)
	}
	return r
}

func text(S set) string {
	var r []string
	for i, n := range names {
		if S>>i&1 == 1 {
			r = append(r, n)
		}
	}
	return "{" + strings.Join(r, " ") + "}"
}

// matching gives some voters one approved candidate each.
type matching struct {
	ballots []set
	paysFor []int // candidate paid by the voter, or -1
	seen    []bool
}

func newMatching(ballots []set) *matching {
	t := &matching{ballots, make([]int, len(ballots)), make([]bool, len(ballots))}
	for v := range t.paysFor {
		t.paysFor[v] = -1
	}
	return t
}

// onePayer finds one more payer for c along an alternating path.
func (t *matching) onePayer(c int) bool {
	for v, b := range t.ballots {
		if t.seen[v] || b>>c&1 == 0 || t.paysFor[v] == c {
			continue
		}
		t.seen[v] = true
		if t.paysFor[v] < 0 || t.onePayer(t.paysFor[v]) {
			t.paysFor[v] = c
			return true
		}
	}
	return false
}

// fund gives q payers to c and keeps the numbers of payers of the candidates funded before.
func (t *matching) fund(c, q int) bool {
	for range q {
		clear(t.seen)
		if !t.onePayer(c) {
			return false
		}
	}
	return true
}

func funded(ballots []set, D set, q int) bool {
	t := newMatching(ballots)
	for c := range names {
		if D>>c&1 == 1 && !t.fund(c, q) {
			return false
		}
	}
	return true
}

// nu is the largest size of a set funded by the voters with these ballots.
func nu(ballots []set, q int) int {
	best := 0
	t := newMatching(ballots)
	var search func(c, size int)
	search = func(c, size int) {
		best = max(best, size)
		if c == len(names) || best >= len(ballots)/q || size+len(names)-c <= best {
			return
		}
		saved := append([]int{}, t.paysFor...)
		if t.fund(c, q) {
			search(c+1, size+1)
		}
		copy(t.paysFor, saved)
		search(c+1, size)
	}
	search(0, 0)
	return best
}

type profile struct {
	ballots []set
	k, q    int
	g       map[set]int
	isFree  map[set]bool
}

func newProfile(ballots []set, k int) *profile {
	return &profile{ballots, k, (len(ballots) + k - 1) / k, map[set]int{}, map[set]bool{}}
}

// add returns the profile after voter j has added X.
func (p *profile) add(j int, X set) *profile {
	b := append([]set{}, p.ballots...)
	b[j] |= X
	return newProfile(b, p.k)
}

func (p *profile) missing(S set) (out []set) {
	for _, b := range p.ballots {
		if b&S == 0 {
			out = append(out, b)
		}
	}
	return
}

// size is g(S) = |S| + nu(out(S)); S is blocked if g(S) >= k + 1.
func (p *profile) size(S set) int {
	r, ok := p.g[S]
	if !ok {
		r = bits.OnesCount32(S) + nu(p.missing(S), p.q)
		p.g[S] = r
	}
	return r
}

func (p *profile) free(T set) bool {
	r, ok := p.isFree[T]
	if !ok {
		r = p.size(T) <= p.k
		for x := T; r && x != 0; x &= x - 1 {
			r = p.free(T &^ (x & -x))
		}
		p.isFree[T] = r
	}
	return r
}

// inClosure: V is a winner of F*, that is, some subset of V is an inclusion-maximal free set.
func (p *profile) inClosure(V set) bool {
	for T := V; ; T = (T - 1) & V {
		if p.free(T) {
			maximal := true
			for c := range names {
				if T>>c&1 == 0 && p.free(T|1<<c) {
					maximal = false
				}
			}
			if maximal {
				return true
			}
		}
		if T == 0 {
			return false
		}
	}
}

func load(file string, to any) {
	b, err := os.ReadFile("data/" + file)
	if err == nil {
		err = json.Unmarshal(b, to)
	}
	if err != nil {
		fmt.Println(err)
		os.Exit(2)
	}
}

var wrong []string

func claim[T comparable](name string, value, expected T) {
	fmt.Printf("%s: %v\n", name, value)
	if value != expected {
		wrong = append(wrong, name)
	}
}

func main() {
	if len(os.Args) < 2 || os.Args[1] != "35" && os.Args[1] != "55" {
		fmt.Println("usage: free_sets_second 35|55 [control|control-list]")
		os.Exit(2)
	}
	small, mode := os.Args[1] == "35", ""
	if len(os.Args) > 2 {
		mode = os.Args[2]
	}
	var data struct {
		K       int
		X, W    string
		Ballots [][2]json.RawMessage // number of voters, ballot
		Table2  []struct {
			S      string `json:"S_in_x1_x2"`
			Values []int
		} `json:"table_2"`
		Table3 [][2]string `json:"table_3"`
		Edges  string      `json:"figure_2_edges"`
	}
	load("profile_"+os.Args[1]+".json", &data)
	X, W := parse(data.X), parse(data.W)
	var ballots []set
	for _, row := range data.Ballots {
		var number int
		var ballot string
		if json.Unmarshal(row[0], &number) != nil || json.Unmarshal(row[1], &ballot) != nil {
			panic("a line of the profile cannot be read")
		}
		for range number {
			ballots = append(ballots, parse(ballot))
		}
	}
	if mode == "control" {
		for j, b := range ballots {
			if b&1 == 1 && bits.OnesCount32(b) >= 2 {
				ballots[j] &^= 1
				fmt.Println("control: one ballot", text(b), "becomes", text(ballots[j]))
				break
			}
		}
	}
	i := -1
	for j, b := range ballots {
		if b == 0 {
			i = j
		}
	}
	before := newProfile(ballots, data.K)
	after := before.add(i, X)
	want := func(at35, at55 int) int {
		if small {
			return at35
		}
		return at55
	}
	claim("voters", len(ballots), want(35, 55))
	fmt.Printf("k %d, q %d, candidates %d\n", before.k, before.q, len(names))
	claim("before the change, W = "+text(W)+" is free", before.free(W), true)

	var listed3 []set
	if small {
		good := 0
		for _, row := range data.Table2 {
			for col, value := range row.Values {
				S := parse(row.S)
				for bit, name := range []string{"y0", "y1", "r0"} {
					if col>>bit&1 == 1 {
						S |= parse(name)
					}
				}
				if nu(before.missing(S), before.q) == value {
					good++
				}
			}
		}
		claim("Table 2, values that agree (of 32)", good, 32)
		good = 0
		for _, row := range data.Table3 {
			S, D := parse(row[0]), parse(row[1])
			listed3 = append(listed3, S)
			if bits.OnesCount32(S)+bits.OnesCount32(D) == 6 && funded(after.missing(S), D, after.q) {
				good++
			}
		}
		claim("Table 3, sets that are funded as listed, sizes adding up to 6 (of 16)", good, 16)
		neighbours, drawn := map[set]bool{}, map[set]bool{}
		for a := range 13 {
			for b := range a {
				for _, ballot := range ballots {
					if pair := set(1<<a | 1<<b); ballot&pair == pair {
						neighbours[pair] = true
					}
				}
			}
		}
		same := true
		for _, e := range strings.Fields(data.Edges) {
			pair := parse(strings.ReplaceAll(e, "-", " "))
			drawn[pair] = true
			same = same && neighbours[pair]
		}
		claim("Figure 2, edges", len(drawn), 29)
		claim("Figure 2, edges are the pairs with a common supporter", same && len(drawn) == len(neighbours), true)
		for _, c := range []string{"x1", "x2", "y0", "y1"} {
			var killed set
			for _, b := range ballots {
				if b&parse(c) != 0 {
					killed |= b & allR
				}
			}
			fmt.Println(c, "kills", text(killed))
		}
	}

	committees, uncovered, free, closure := 0, 0, 0, map[set]bool{}
	for V := set(0); V < 1<<len(names); V++ {
		if bits.OnesCount32(V) != data.K || V&X != X {
			continue
		}
		committees++
		covered := false
		for _, S := range listed3 {
			covered = covered || S&^V == 0
		}
		if !covered {
			uncovered++
		}
		if after.free(V) {
			free++
		}
		if after.inClosure(V) {
			closure[V] = true
		}
	}
	claim("committees that contain X", committees, 91)
	if small {
		claim("committees that contain X and none of the 16 sets of Table 3", uncovered, 0)
	}
	claim("free committees that contain X after the change", free, 0)
	claim("of the committees that contain X, in F* after the change", len(closure), 46)

	disjoint, meeting := 0, 0
	for V := range closure {
		byDisjoint, byMeeting := false, false
		tried := map[set]bool{}
		for j, b := range after.ballots {
			if tried[b] || V&^b == 0 {
				continue
			}
			tried[b] = true
			if !after.add(j, V).inClosure(V) {
				byDisjoint = byDisjoint || b&V == 0
				byMeeting = byMeeting || b&V != 0
			}
		}
		if byDisjoint {
			disjoint++
		} else if byMeeting {
			meeting++
		}
	}
	claim("of these, excluded by a voter with a ballot disjoint from V", disjoint, want(40, 46))
	claim("of these, excluded only by voters whose ballots meet V", meeting, want(6, 0))

	if !small {
		var list [][2]string
		load("excluding_voters_55.json", &list)
		if mode == "control-list" {
			fmt.Println("control: every line of the list gets the last ballot")
		}
		inList, good := map[set]bool{}, 0
		all := true
		for _, line := range list {
			V, b := parse(line[0]), parse(line[1])
			if mode == "control-list" {
				b = parse(list[len(list)-1][1])
			}
			inList[V] = true
			all = all && closure[V]
			for j, ballot := range after.ballots {
				if ballot == b && b&V == 0 {
					if !after.add(j, V).inClosure(V) {
						good++
					}
					break
				}
			}
		}
		claim("the list names exactly the committees in F*", all && len(inList) == len(closure) && len(list) == len(inList), true)
		claim("list of excluding voters, lines that hold (of 46)", good, 46)
	}
	if len(wrong) > 0 {
		fmt.Println("RESULT: FAILS:", strings.Join(wrong, "; "))
		os.Exit(1)
	}
	fmt.Println("RESULT: all claims hold")
}
