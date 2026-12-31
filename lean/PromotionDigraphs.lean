import Mathlib

/-!
# Promotion digraphs determine increasing tableaux, prefix by prefix

About Conjecture 3.28 of Rebecca Patrias, Oliver Pechenik and Jessica Striker, *Promotion digraphs*,
https://arxiv.org/abs/2508.10969.

* `prefix_rows`: if the promotion digraphs of two increasing tableaux with the same number `r ≥ 2` of
  rows agree in all arrows out of the labels `1, ..., n`, then each of these labels lies in the same
  rows of both tableaux, and so does the label `n + 1` if it occurs in both or in neither. The numbers
  of columns may differ.
* `main`: the conjecture, which is the case `n = q`.

A Lean label of value `k` is the paper's label `k + 1`; rows and columns are counted from 0.

Outline. Part 0 and Part 1 replace the literal sliding process by a flow path in a filling with natural
numbers. Part 2 and Part 3 collect facts about one step. Part 4 compares two states with the same moving
labels: a label `u` that only one of them has in row `i` stays such a label, or passes this role on to a
larger label `w` (a hop). Part 5 shows that after a hop the pair (first label `d`, present label `u`) is
locked, and that a lock persists, so `d` never leaves its row upward. In Part 6 this contradicts the fact
that `d` is at the first corner just before its own step.
-/

namespace OMA.S_arxiv_2508_10969_c2

/-- A filling of the `r` by `c` rectangle with labels in `[q]`. A Lean label of value `k` is the
paper's label `k + 1`. -/
abbrev Filling (r c q : ℕ) := Fin r → Fin c → Fin q

/-- Rows increase strictly from left to right, columns from top to bottom. -/
def Increasing {r c q : ℕ} (T : Filling r c q) : Prop :=
  (∀ i, StrictMono (T i)) ∧ ∀ j, StrictMono fun i => T i j

/-- A partly slid filling; `none` is a dot. -/
abbrev Board (r c q : ℕ) := Fin r → Fin c → Option (Fin q)

/-- The boxes `(i, j)` and `(i', j')` share an edge. -/
def Adjacent {r c : ℕ} (i : Fin r) (j : Fin c) (i' : Fin r) (j' : Fin c) : Prop :=
  (i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)) ∨
    (j = j' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val))

open Classical in
/-- All dots next to a label `b` and all labels `b` next to a dot change places at once. -/
noncomputable def slide {r c q : ℕ} (b : Fin q) (B : Board r c q) : Board r c q := fun i j =>
  if B i j = none ∧ ∃ i' j', Adjacent i j i' j' ∧ B i' j' = some b then some b
  else if B i j = some b ∧ ∃ i' j', Adjacent i j i' j' ∧ B i' j' = none then none
  else B i j

/-- The label `k` places after `a` in the cyclic order of `[q]`. -/
def after {q : ℕ} (a : Fin q) (k : ℕ) : Fin q := ⟨(a.val + k) % q, Nat.mod_lt _ a.pos⟩

/-- K-gromotion that starts with the label `a`: erase `a`, then slide the next `k` labels. -/
noncomputable def board {r c q : ℕ} (a : Fin q) (T : Filling r c q) : ℕ → Board r c q
  | 0 => fun i j => if T i j = a then none else some (T i j)
  | k + 1 => slide (after a (k + 1)) (board a T k)

/-- K-gromotion: when the other `q - 1` labels have been slid, every dot becomes `a`. -/
noncomputable def gromotion {r c q : ℕ} (a : Fin q) (T : Filling r c q) : Filling r c q :=
  fun i j => (board a T (q - 1) i j).getD a

/-- The filling after gromotion with the first `n` labels. -/
noncomputable def orbit {r c q : ℕ} (T : Filling r c q) : ℕ → Filling r c q
  | 0 => T
  | n + 1 => if h : n < q then gromotion ⟨n, h⟩ (orbit T n) else orbit T n

/-- The arrows of the promotion digraphs (Definition 3.11). `prom T i a b` says that there is an arrow
from `a` to `b` in the digraph of the rows with indices `i` and `i + 1` counted from 0, which is the
paper's `prom_{i+1}(T)`: in the gromotion that starts with `a`, applied after those of all smaller
labels, some label `b` moves up from row `i + 1` to row `i`. -/
def prom {r c q : ℕ} (T : Filling r c q) (i : ℕ) (a b : Fin q) : Prop :=
  ∃ k, k + 1 < q ∧ b = after a (k + 1) ∧ ∃ (x y : Fin r) (j : Fin c), x.val = i ∧ y.val = i + 1 ∧
    board a (orbit T a) k x j = none ∧ board a (orbit T a) k y j = some b

/-! ## Part 0. Natural-number model

`V : ℕ → ℕ → ℕ` holds the values at time `n` (after `n` steps, `0 ≤ n ≤ q`).  A label `v` that has not
been recycled is stored as `v`, a recycled one as `v + q`, and every cell outside the rectangle holds
`n + q`.  So the cyclic order starting at `n` is the usual order. -/

/-- `V` is a legal state at time `n`. -/
structure Good (r c q n : ℕ) (V : ℕ → ℕ → ℕ) : Prop where
  lo : ∀ x y, n ≤ V x y
  hi : ∀ x y, x < r → y < c → V x y < n + q
  out : ∀ x y, ¬ (x < r ∧ y < c) → V x y = n + q
  row : ∀ x y, x < r → y < c → V x y < V x (y + 1)
  col : ∀ x y, x < r → y < c → V x y < V (x + 1) y

/-- The cells that ever carry a dot in step `n`: the flow path. -/
inductive Path (r c n : ℕ) (V : ℕ → ℕ → ℕ) : ℕ → ℕ → Prop
  | start : 0 < r → 0 < c → V 0 0 = n → Path r c n V 0 0
  | right (x y : ℕ) : Path r c n V x y → V x (y + 1) ≤ V (x + 1) y → y + 1 < c →
      Path r c n V x (y + 1)
  | down (x y : ℕ) : Path r c n V x y → V (x + 1) y ≤ V x (y + 1) → x + 1 < r →
      Path r c n V (x + 1) y

/-- The path goes down from `(i, j)` to `(i + 1, j)`: the label at `(i + 1, j)` moves up. -/
def Cross (r c n : ℕ) (V : ℕ → ℕ → ℕ) (i j : ℕ) : Prop :=
  Path r c n V i j ∧ i + 1 < r ∧ V (i + 1) j ≤ V i (j + 1)

open Classical in
/-- One step: a path cell receives the smaller of its right and lower neighbours. -/
noncomputable def step (r c q n : ℕ) (V : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun x y =>
  if x < r ∧ y < c then
    if Path r c n V x y then min (V x (y + 1)) (V (x + 1) y) else V x y
  else n + q + 1

section model
variable {r c q n : ℕ} {V : ℕ → ℕ → ℕ}

theorem Path.lt {x y : ℕ} (h : Path r c n V x y) : x < r ∧ y < c := by
  induction h with
  | start h1 h2 _ => exact ⟨h1, h2⟩
  | right x y _ _ h ih => exact ⟨ih.1, h⟩
  | down x y _ _ h ih => exact ⟨h, ih.2⟩

theorem Path.start_eq {x y : ℕ} (h : Path r c n V x y) : V 0 0 = n := by
  induction h with
  | start _ _ h => exact h
  | right x y _ _ h ih => exact ih
  | down x y _ _ h ih => exact ih

theorem step_path {x y : ℕ} (h : Path r c n V x y) :
    step r c q n V x y = min (V x (y + 1)) (V (x + 1) y) := by
  unfold step; rw [ite_eq_left h.lt, ite_eq_left h]

theorem step_not_path {x y : ℕ} (hx : x < r) (hy : y < c) (h : ¬ Path r c n V x y) :
    step r c q n V x y = V x y := by
  unfold step; rw [ite_eq_left ⟨hx, hy⟩, ite_eq_right h]

theorem step_out {x y : ℕ} (h : ¬ (x < r ∧ y < c)) : step r c q n V x y = n + q + 1 := by
  unfold step; rw [ite_eq_right h]

/-- A path cell strictly grows. -/
theorem Good.lt_step (g : Good r c q n V) {x y : ℕ} (h : Path r c n V x y) :
    V x y < step r c q n V x y := by
  rw [step_path h]
  exact lt_min (g.row x y h.lt.1 h.lt.2) (g.col x y h.lt.1 h.lt.2)

theorem Good.le_step (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) :
    V x y ≤ step r c q n V x y := by
  by_cases h : Path r c n V x y
  · exact (g.lt_step h).le
  · rw [step_not_path hx hy h]

theorem Good.lt_step_iff (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) :
    V x y < step r c q n V x y ↔ Path r c n V x y := by
  refine ⟨fun h => ?_, g.lt_step⟩
  by_contra h'
  rw [step_not_path hx hy h'] at h
  exact lt_irrefl _ h

theorem Good.le_all (g : Good r c q n V) (x y : ℕ) : V x y ≤ n + q := by
  by_cases h : x < r ∧ y < c
  · exact (g.hi x y h.1 h.2).le
  · exact (g.out x y h).le

theorem Good.step_le (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) :
    step r c q n V x y ≤ n + q := by
  by_cases h : Path r c n V x y
  · rw [step_path h]; exact (min_le_left _ _).trans (g.le_all _ _)
  · rw [step_not_path hx hy h]; exact g.le_all _ _

/-- The smallest possible value sits only at the first corner. -/
theorem Good.eq_n (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) (h : V x y = n) :
    x = 0 ∧ y = 0 := by
  constructor
  · rcases x with _ | x
    · rfl
    · have := g.col x y (by omega) hy
      have := g.lo x y
      omega
  · rcases y with _ | y
    · rfl
    · have := g.row x y hx (by omega)
      have := g.lo x y
      omega

theorem Good.lt_step_all (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) :
    n < step r c q n V x y := by
  by_cases h : Path r c n V x y
  · exact (g.lo x y).trans_lt (g.lt_step h)
  · rw [step_not_path hx hy h]
    rcases (g.lo x y).lt_or_eq with h1 | h1
    · exact h1
    · obtain ⟨rfl, rfl⟩ := g.eq_n hx hy h1.symm
      exact absurd (Path.start hx hy h1.symm) h

/-- Increasing in the cyclic order is preserved, with the order now starting at `n + 1`. -/
theorem Good.next (g : Good r c q n V) : Good r c q (n + 1) (step r c q n V) where
  lo x y := by
    by_cases h : x < r ∧ y < c
    · exact g.lt_step_all h.1 h.2
    · rw [step_out h]; omega
  hi x y hx hy := by have := g.step_le hx hy; omega
  out x y h := by rw [step_out h]; omega
  row x y hx hy := by
    by_cases hy' : y + 1 < c
    swap
    · rw [step_out (x := x) (y := y + 1) (by omega)]
      have := g.step_le hx hy; omega
    by_cases h : Path r c n V x y
    · rw [step_path h]
      by_cases h' : Path r c n V x (y + 1)
      · exact (min_le_left _ _).trans_lt (g.lt_step h')
      · rw [step_not_path hx hy' h']
        have : ¬ V x (y + 1) ≤ V (x + 1) y := fun h2 => h' (Path.right x y h h2 hy')
        exact (min_le_right _ _).trans_lt (by omega)
    · rw [step_not_path hx hy h]
      exact (g.row x y hx hy).trans_le (g.le_step hx hy')
  col x y hx hy := by
    by_cases hx' : x + 1 < r
    swap
    · rw [step_out (x := x + 1) (y := y) (by omega)]
      have := g.step_le hx hy; omega
    by_cases h : Path r c n V x y
    · rw [step_path h]
      by_cases h' : Path r c n V (x + 1) y
      · exact (min_le_right _ _).trans_lt (g.lt_step h')
      · rw [step_not_path hx' hy h']
        have : ¬ V (x + 1) y ≤ V x (y + 1) := fun h2 => h' (Path.down x y h h2 hx')
        exact (min_le_left _ _).trans_lt (by omega)
    · rw [step_not_path hx hy h]
      exact (g.col x y hx hy).trans_le (g.le_step hx' hy)

/-- Where the value of a path cell other than the first corner goes. -/
theorem Path.pred (_g : Good r c q n V) {x y : ℕ} (h : Path r c n V x y) :
    (x = 0 ∧ y = 0) ∨
    (∃ y', y = y' + 1 ∧ Path r c n V x y' ∧ V x y ≤ V (x + 1) y' ∧
      step r c q n V x y' = V x y) ∨
    (∃ x', x = x' + 1 ∧ Cross r c n V x' y ∧ step r c q n V x' y = V x y) := by
  cases h with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | right x y h1 h2 h3 =>
    exact Or.inr (Or.inl ⟨y, rfl, h1, h2, by rw [step_path h1]; exact min_eq_left h2⟩)
  | down x y h1 h2 h3 =>
    exact Or.inr (Or.inr ⟨x, rfl, ⟨h1, h3, h2⟩, by rw [step_path h1]; exact min_eq_right h2⟩)

/-- Where the new value of a cell came from, if it is not the recycled label. -/
theorem Good.step_src (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c)
    (h : step r c q n V x y < n + q) :
    (¬ Path r c n V x y ∧ step r c q n V x y = V x y) ∨
    (Path r c n V x y ∧ y + 1 < c ∧ V x (y + 1) ≤ V (x + 1) y ∧
      step r c q n V x y = V x (y + 1)) ∨
    (Cross r c n V x y ∧ step r c q n V x y = V (x + 1) y) := by
  by_cases hp : Path r c n V x y
  · right
    rw [step_path hp] at h ⊢
    rcases le_total (V x (y + 1)) (V (x + 1) y) with h1 | h1
    · left
      rw [min_eq_left h1] at h ⊢
      refine ⟨hp, ?_, h1, rfl⟩
      by_contra h2
      have := g.out x (y + 1) (by omega)
      omega
    · right
      rw [min_eq_right h1] at h ⊢
      refine ⟨⟨hp, ?_, h1⟩, rfl⟩
      by_contra h2
      have := g.out (x + 1) y (by omega)
      omega
  · exact Or.inl ⟨hp, step_not_path hx hy hp⟩

/-- If the label is present the path reaches the last corner. -/
theorem Good.path_last (g : Good r c q n V) (hr : 0 < r) (hc : 0 < c) (h0 : V 0 0 = n) :
    Path r c n V (r - 1) (c - 1) := by
  have key : ∀ k, k ≤ (r - 1) + (c - 1) → ∃ x y, x + y = k ∧ Path r c n V x y := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, 0, rfl, Path.start hr hc h0⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, y, hxy, hp⟩ := ih (by omega)
      have hl := hp.lt
      rcases le_total (V x (y + 1)) (V (x + 1) y) with h1 | h1
      · refine ⟨x, y + 1, by omega, Path.right x y hp h1 ?_⟩
        by_contra h2
        have e1 := g.out x (y + 1) (by omega)
        have e2 := g.hi (x + 1) y
        by_cases h3 : x + 1 < r
        · have := e2 h3 hl.2; omega
        · omega
      · refine ⟨x + 1, y, by omega, Path.down x y hp h1 ?_⟩
        by_contra h2
        have e1 := g.out (x + 1) y (by omega)
        have e2 := g.hi x (y + 1) hl.1
        by_cases h3 : y + 1 < c
        · have := e2 h3; omega
        · omega
  obtain ⟨x, y, hxy, hp⟩ := key _ le_rfl
  have hl := hp.lt
  obtain rfl : x = r - 1 := by omega
  obtain rfl : y = c - 1 := by omega
  exact hp

/-- The path crosses every row boundary above any of its cells. -/
theorem Path.cross {x y : ℕ} (h : Path r c n V x y) : ∀ i < x, ∃ j, Cross r c n V i j := by
  induction h with
  | start => intro i hi; omega
  | right x y _ _ _ ih => exact ih
  | down x y h1 h2 h3 ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact ih i h
    · exact ⟨y, h1, h3, h2⟩

/-- Something moves up over every boundary in step `n` iff the label `n` is present. -/
theorem Good.exists_cross (g : Good r c q n V) (hc : 0 < c) {i : ℕ} (hi : i + 1 < r) :
    (∃ j, Cross r c n V i j) ↔ V 0 0 = n := by
  constructor
  · rintro ⟨j, h, _⟩; exact h.start_eq
  · intro h0
    exact (g.path_last (by omega) hc h0).cross i (by omega)

/-- Value moved over a boundary. -/
theorem Cross.step_eq {i j : ℕ} (h : Cross r c n V i j) :
    step r c q n V i j = V (i + 1) j := by
  rw [step_path h.1]; exact min_eq_right h.2.2

/-- The value `v` occurs in some row `≤ i`. -/
def Up (r c : ℕ) (V : ℕ → ℕ → ℕ) (i v : ℕ) : Prop :=
  ∃ x y, x ≤ i ∧ x < r ∧ y < c ∧ V x y = v

/-- One step for the highest row of a label. -/
theorem Good.up_step (g : Good r c q n V) {i v : ℕ} (h1 : n < v) (h2 : v < n + q) :
    Up r c (step r c q n V) i v ↔
      Up r c V i v ∨ ∃ j, Cross r c n V i j ∧ V (i + 1) j = v := by
  constructor
  · rintro ⟨x, y, hi, hx, hy, he⟩
    rcases g.step_src hx hy (by omega) with ⟨_, h⟩ | ⟨_, h3, _, h⟩ | ⟨h3, h⟩
    · exact Or.inl ⟨x, y, hi, hx, hy, by omega⟩
    · exact Or.inl ⟨x, y + 1, hi, hx, h3, by omega⟩
    · rcases hi.lt_or_eq with h4 | rfl
      · exact Or.inl ⟨x + 1, y, h4, h3.2.1, hy, by omega⟩
      · exact Or.inr ⟨y, h3, by omega⟩
  · rintro (⟨x, y, hi, hx, hy, rfl⟩ | ⟨j, hc', rfl⟩)
    · by_cases hp : Path r c n V x y
      · rcases hp.pred g with ⟨rfl, rfl⟩ | ⟨y', rfl, hp', _, he⟩ | ⟨x', rfl, hc', he⟩
        · have := hp.start_eq; omega
        · exact ⟨x, y', hi, hx, by omega, he⟩
        · exact ⟨x', y, by omega, by omega, hy, he⟩
      · exact ⟨x, y, hi, hx, hy, step_not_path hx hy hp⟩
    · exact ⟨i, j, le_rfl, hc'.1.lt.1, hc'.1.lt.2, hc'.step_eq⟩

/-- A value other than the current one is present before the step iff it is present after. -/
theorem Good.present_step (g : Good r c q n V) {v : ℕ} (h1 : n < v) (h2 : v < n + q) :
    Up r c (step r c q n V) r v ↔ Up r c V r v := by
  rw [g.up_step h1 h2, or_iff_left]
  rintro ⟨j, h, _⟩
  have := h.2.1
  omega

end model

/-! ## Part 1. The bridge from boards and slides to the model -/

/-- The label of a natural number. -/
def lab {q : ℕ} (a : Fin q) (v : ℕ) : Fin q := ⟨v % q, Nat.mod_lt _ a.pos⟩

theorem mod_inj {q u v : ℕ} (h : u % q = v % q) (h1 : u < v + q) (h2 : v < u + q) : u = v := by
  rcases le_total u v with h3 | h3
  · have := Nat.eq_zero_of_dvd_of_lt
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)) (by omega : v - u < q)
    omega
  · have := Nat.eq_zero_of_dvd_of_lt
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)) (by omega : u - v < q)
    omega

theorem lab_inj {q : ℕ} {a : Fin q} {u v : ℕ} (h1 : u < v + q) (h2 : v < u + q) :
    lab a u = lab a v ↔ u = v := by
  constructor
  · intro h; exact mod_inj (congrArg Fin.val h) h1 h2
  · rintro rfl; rfl

theorem lab_self {q : ℕ} (a : Fin q) : lab a a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

section bridge
variable {r c q : ℕ}

/-- Every intermediate board of one gromotion step, in terms of the values before and after:
a cell shows its old value until the slide of that value, its new value from the slide of the new
value on, and a dot between. -/
theorem board_eq (a : Fin q) (T : Filling r c q) {V : ℕ → ℕ → ℕ} (g : Good r c q a V)
    (hT : ∀ i j, T i j = lab a (V i.val j.val)) (k : ℕ) (hk : k < q) (i : Fin r) (j : Fin c) :
    board a T k i j =
      if a.val + k < V i j then some (lab a (V i j))
      else if step r c q a V i j ≤ a.val + k then some (lab a (step r c q a V i j)) else none := by
  induction k generalizing i j with
  | zero =>
    have h1 := g.lo i.val j.val
    have h2 := g.hi i.val j.val i.isLt j.isLt
    have h3 := g.lt_step_all i.isLt j.isLt
    unfold board
    rw [hT]
    by_cases h : V i j = a.val
    · rw [ite_eq_left (by rw [h, lab_self]), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right, ite_eq_left (by omega)]
      intro h4
      rw [← lab_self a] at h4
      exact h ((lab_inj (by omega) (by omega)).1 (by rw [lab_self a] at h4 ⊢; exact h4))
  | succ k ih =>
    have ih := ih (by omega)
    have hN : ∀ (i : Fin r) (j : Fin c), board a T k i j = none ↔
        V i j ≤ a.val + k ∧ a.val + k < step r c q a V i j := by
      intro i j
      rw [ih]
      split_ifs with h1 h2
      · simp; omega
      · simp; omega
      · simp; omega
    have hS : ∀ (i : Fin r) (j : Fin c), board a T k i j = some (after a (k + 1)) ↔
        V i j = a.val + k + 1 := by
      intro i j
      have e : after a (k + 1) = lab a (a.val + k + 1) := rfl
      have h1 := g.lo i.val j.val
      have h2 := g.hi i.val j.val i.isLt j.isLt
      have h3 := g.lt_step_all i.isLt j.isLt
      have h4 := g.step_le i.isLt j.isLt
      have h5 := g.le_step i.isLt j.isLt
      rw [ih, e]
      split_ifs with h6 h7
      · rw [Option.some_inj, lab_inj (by omega) (by omega)]
      · rw [Option.some_inj, lab_inj (by omega) (by omega)]; omega
      · simp; omega
    have h1 := g.lo i.val j.val
    have h2 := g.hi i.val j.val i.isLt j.isLt
    have h3 := g.lt_step_all i.isLt j.isLt
    have h4 := g.step_le i.isLt j.isLt
    have h5 := g.le_step i.isLt j.isLt
    -- a dot has a neighbour with the label iff the new value is the label
    have hA : V i j ≤ a.val + k → a.val + k < step r c q a V i j →
        ((∃ i' j', Adjacent i j i' j' ∧ V (i' : Fin r).val (j' : Fin c).val = a.val + k + 1) ↔
          step r c q a V i j = a.val + k + 1) := by
      intro h6 h7
      have hp : Path r c a V i j := (g.lt_step_iff i.isLt j.isLt).1 (by omega)
      constructor
      · rintro ⟨i', j', hadj, hv⟩
        rw [step_path hp] at h7 ⊢
        have m1 := min_le_left (V i (j + 1)) (V (i + 1) j)
        have m2 := min_le_right (V i (j + 1)) (V (i + 1) j)
        rcases hadj with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
        · rw [← h] at hv; omega
        · have := g.row i j' i.isLt j'.isLt
          rw [h] at this; omega
        · rw [← h] at hv; omega
        · have := g.col i' j i'.isLt j.isLt
          rw [h] at this; omega
      · intro h8
        rcases g.step_src i.isLt j.isLt (by omega) with ⟨h9, _⟩ | ⟨_, h9, _, h10⟩ | ⟨h9, h10⟩
        · exact absurd hp h9
        · exact ⟨i, ⟨j + 1, h9⟩, Or.inl ⟨rfl, Or.inl rfl⟩, by simp only; omega⟩
        · exact ⟨⟨i + 1, h9.2.1⟩, j, Or.inr ⟨rfl, Or.inl rfl⟩, by simp only; omega⟩
    -- a cell with the label has a dot next to it iff it is on the path
    have hB : V i j = a.val + k + 1 →
        ((∃ i' j', Adjacent i j i' j' ∧ V (i' : Fin r).val (j' : Fin c).val ≤ a.val + k ∧
          a.val + k < step r c q a V (i' : Fin r).val (j' : Fin c).val) ↔
          Path r c a V i j) := by
      intro h6
      constructor
      · rintro ⟨i', j', hadj, hv, hv'⟩
        have hp : Path r c a V i' j' := (g.lt_step_iff i'.isLt j'.isLt).1 (by omega)
        rw [step_path hp] at hv'
        have m1 := min_le_left (V i' (j' + 1)) (V (i' + 1) j')
        have m2 := min_le_right (V i' (j' + 1)) (V (i' + 1) j')
        rcases hadj with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
        · have := g.row i j i.isLt j.isLt
          rw [h] at this; omega
        · rw [← h] at h6 ⊢
          exact Path.right _ _ hp (by omega) (by omega)
        · have := g.col i j i.isLt j.isLt
          rw [h] at this; omega
        · rw [← h] at h6 ⊢
          exact Path.down _ _ hp (by omega) (by omega)
      · intro hp
        rcases hp.pred g with ⟨h7, h8⟩ | ⟨y', h7, hp', _, he⟩ | ⟨x', h7, hc', he⟩
        · have := hp.start_eq
          rw [h7, h8] at h6; omega
        · refine ⟨i, ⟨y', by omega⟩, Or.inl ⟨rfl, Or.inr h7.symm⟩, ?_, ?_⟩
          · have := g.lt_step hp'; simp only; omega
          · simp only; omega
        · refine ⟨⟨x', by omega⟩, j, Or.inr ⟨rfl, Or.inr h7.symm⟩, ?_, ?_⟩
          · have := g.lt_step hc'.1; simp only; omega
          · simp only; omega
    have e : after a (k + 1) = lab a (a.val + k + 1) := rfl
    have s1 : (board a T k i j = none ∧
        ∃ i' j', Adjacent i j i' j' ∧ board a T k i' j' = some (after a (k + 1))) ↔
        (V i j ≤ a.val + k ∧ a.val + k < step r c q a V i j) ∧
          ∃ i' j', Adjacent i j i' j' ∧ V (i' : Fin r).val (j' : Fin c).val = a.val + k + 1 :=
      and_congr (hN i j) (exists_congr fun i' => exists_congr fun j' =>
        and_congr_right fun _ => hS i' j')
    have s2 : (board a T k i j = some (after a (k + 1)) ∧
        ∃ i' j', Adjacent i j i' j' ∧ board a T k i' j' = none) ↔
        V i j = a.val + k + 1 ∧ ∃ i' j', Adjacent i j i' j' ∧
          V (i' : Fin r).val (j' : Fin c).val ≤ a.val + k ∧
          a.val + k < step r c q a V (i' : Fin r).val (j' : Fin c).val :=
      and_congr (hS i j) (exists_congr fun i' => exists_congr fun j' =>
        and_congr_right fun _ => hN i' j')
    show slide (after a (k + 1)) (board a T k) i j = _
    unfold slide
    by_cases c1 : V i j ≤ a.val + k
    · have n2 := mt s2.1 (fun h => by have := h.1; omega)
      by_cases c2 : a.val + k < step r c q a V i j
      · rw [ite_eq_right (by omega : ¬ a.val + (k + 1) < V i j)]
        by_cases c3 : step r c q a V i j = a.val + k + 1
        · rw [ite_eq_left (s1.2 ⟨⟨c1, c2⟩, (hA c1 c2).2 c3⟩), ite_eq_left (by omega), c3, e]
        · rw [ite_eq_right (mt s1.1 fun h => c3 ((hA c1 c2).1 h.2)), ite_eq_right n2,
            ite_eq_right (by omega)]
          exact (hN i j).2 ⟨c1, c2⟩
      · rw [ite_eq_right (mt s1.1 fun h => c2 h.1.2), ite_eq_right n2, ih,
          ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
    · rw [ite_eq_right (mt s1.1 fun h => c1 h.1.1)]
      by_cases c2 : V i j = a.val + k + 1
      · by_cases hp : Path r c a V i j
        · have := g.lt_step hp
          rw [ite_eq_left (s2.2 ⟨c2, (hB c2).2 hp⟩), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        · have := step_not_path (q := q) i.isLt j.isLt hp
          rw [ite_eq_right (mt s2.1 fun h => hp ((hB c2).1 h.2)), ih, ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), this]
      · rw [ite_eq_right (mt s2.1 fun h => c2 h.1), ih, ite_eq_left (by omega),
          ite_eq_left (by omega)]

/-- One gromotion step is one step of the model. -/
theorem gromotion_eq (a : Fin q) (T : Filling r c q) {V : ℕ → ℕ → ℕ} (g : Good r c q a V)
    (hT : ∀ i j, T i j = lab a (V i.val j.val)) (i : Fin r) (j : Fin c) :
    gromotion a T i j = lab a (step r c q a V i j) := by
  have hq := a.pos
  have h2 := g.hi i.val j.val i.isLt j.isLt
  have h4 := g.step_le i.isLt j.isLt
  unfold gromotion
  rw [board_eq a T g hT (q - 1) (by omega), ite_eq_right (by omega)]
  split_ifs with h
  · rfl
  · have : step r c q a V i j = a.val + q := by omega
    rw [this]
    apply Fin.ext
    simp [lab, Nat.mod_eq_of_lt a.isLt]

/-- The model state after `n` steps. -/
noncomputable def vals (T : Filling r c q) : ℕ → ℕ → ℕ → ℕ
  | 0 => fun x y => if h : x < r ∧ y < c then (T ⟨x, h.1⟩ ⟨y, h.2⟩).val else q
  | n + 1 => step r c q n (vals T n)

theorem vals_zero (T : Filling r c q) (i : Fin r) (j : Fin c) : vals T 0 i j = (T i j).val := by
  simp [vals]

theorem good_vals {T : Filling r c q} (hT : Increasing T) (n : ℕ) :
    Good r c q n (vals T n) := by
  induction n with
  | zero =>
    have hout : ∀ x y, ¬ (x < r ∧ y < c) → vals T 0 x y = q := by
      intro x y h; simp only [vals]; rw [dite_eq_right h]
    have hin : ∀ x y (hx : x < r) (hy : y < c), vals T 0 x y = (T ⟨x, hx⟩ ⟨y, hy⟩).val := by
      intro x y hx hy; simp only [vals]; rw [dite_eq_left ⟨hx, hy⟩]
    refine ⟨fun _ _ => Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy; rw [hin x y hx hy, Nat.zero_add]; exact (T _ _).isLt
    · intro x y h; rw [hout x y h, Nat.zero_add]
    · intro x y hx hy
      rw [hin x y hx hy]
      by_cases h : y + 1 < c
      · rw [hin x (y + 1) hx h]
        exact hT.1 ⟨x, hx⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self y))
      · rw [hout x (y + 1) (by omega)]; exact (T _ _).isLt
    · intro x y hx hy
      rw [hin x y hx hy]
      by_cases h : x + 1 < r
      · rw [hin (x + 1) y h hy]
        exact hT.2 ⟨y, hy⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self x))
      · rw [hout (x + 1) y (by omega)]; exact (T _ _).isLt
  | succ n ih => exact ih.next

/-- The literal orbit is the model read modulo `q`. -/
theorem orbit_val {T : Filling r c q} (hT : Increasing T) {n : ℕ} (hn : n ≤ q)
    (i : Fin r) (j : Fin c) : (orbit T n i j).val = vals T n i j % q := by
  induction n generalizing i j with
  | zero => rw [vals_zero, Nat.mod_eq_of_lt (T i j).isLt]; rfl
  | succ n ih =>
    have h : n < q := hn
    have ih := ih h.le
    simp only [orbit, dite_eq_left h]
    rw [gromotion_eq ⟨n, h⟩ (orbit T n) (good_vals hT n) (fun i j => Fin.ext (ih i j))]
    rfl

/-- The dots of the board of step `a` when the slide of `a + k + 1` is about to happen. -/
theorem board_none {T : Filling r c q} (hT : Increasing T) (a : Fin q) {k : ℕ} (hk : k < q)
    (i : Fin r) (j : Fin c) : board a (orbit T a) k i j = none ↔
      vals T a i j ≤ a.val + k ∧ a.val + k < vals T (a + 1) i j := by
  have e : vals T (a.val + 1) = step r c q a (vals T a) := rfl
  rw [e, board_eq a _ (good_vals hT a) (fun i j => Fin.ext (orbit_val hT a.isLt.le i j)) k hk]
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · simp; omega

theorem board_some {T : Filling r c q} (hT : Increasing T) (a : Fin q) {k : ℕ} (hk : k + 1 < q)
    (i : Fin r) (j : Fin c) : board a (orbit T a) k i j = some (after a (k + 1)) ↔
      vals T a i j = a.val + k + 1 := by
  have g := good_vals hT a
  have e : after a (k + 1) = lab a (a.val + k + 1) := rfl
  have h1 := g.lo i.val j.val
  have h2 := g.hi i.val j.val i.isLt j.isLt
  have h3 := g.lt_step_all i.isLt j.isLt
  have h4 := g.step_le i.isLt j.isLt
  have h5 := g.le_step i.isLt j.isLt
  rw [board_eq a _ g (fun i j => Fin.ext (orbit_val hT a.isLt.le i j)) k (by omega), e]
  split_ifs with h6 h7
  · rw [Option.some_inj, lab_inj (by omega) (by omega)]
  · rw [Option.some_inj, lab_inj (by omega) (by omega)]; omega
  · simp; omega

/-- The arrows are the crossings of the flow path. -/
theorem prom_iff {T : Filling r c q} (hT : Increasing T) (i : ℕ) (a b : Fin q) :
    prom T i a b ↔ ∃ j, Cross r c a (vals T a) i j ∧ vals T a (i + 1) j % q = b := by
  have g := good_vals hT a
  constructor
  · rintro ⟨k, hk, rfl, x, y, j, rfl, hy, h1, h2⟩
    rw [board_none hT a (by omega)] at h1
    rw [board_some hT a hk, hy] at h2
    have hp : Path r c a (vals T a) x j := (g.lt_step_iff x.isLt j.isLt).1 (by
      have e : vals T (a.val + 1) = step r c q a (vals T a) := rfl
      rw [← e]; omega)
    have e : vals T (a.val + 1) x j = _ := step_path (q := q) hp
    rw [e] at h1
    have := min_le_left (vals T a x (j + 1)) (vals T a (x + 1) j)
    refine ⟨j, ⟨hp, by omega, by omega⟩, ?_⟩
    rw [h2]; rfl
  · rintro ⟨j, hc, hb⟩
    have h1 := g.lt_step hc.1
    have h2 := g.lo i j
    have h3 := g.hi (i + 1) j hc.2.1 hc.1.lt.2
    have h4 : step r c q a (vals T a) i j = _ := hc.step_eq
    have hk : vals T a (i + 1) j = a.val + (vals T a (i + 1) j - a.val - 1) + 1 := by omega
    have hb' : b = after a ((vals T a (i + 1) j - a.val - 1) + 1) := by
      apply Fin.ext
      rw [← hb]
      simp only [after]
      congr 1
    refine ⟨vals T a (i + 1) j - a.val - 1, by omega, hb', ⟨i, hc.1.lt.1⟩, ⟨i + 1, hc.2.1⟩,
      ⟨j, hc.1.lt.2⟩, rfl, rfl, ?_, ?_⟩
    · rw [board_none hT a (by omega)]
      have e : vals T (a.val + 1) = step r c q a (vals T a) := rfl
      rw [e]
      simp only
      omega
    · rw [hb', board_some hT a (by omega)]
      exact hk

end bridge

/-! ## Part 2. Used labels -/

section reduce
variable {r c q : ℕ}

theorem present_iff {T : Filling r c q} (hT : Increasing T) (b : Fin q) {t : ℕ} (ht : t ≤ b.val) :
    Up r c (vals T t) r b ↔ ∃ i j, T i j = b := by
  induction t with
  | zero =>
    constructor
    · rintro ⟨x, y, _, hx, hy, h⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Fin.ext (by rw [← h, ← vals_zero T ⟨x, hx⟩ ⟨y, hy⟩])⟩
    · rintro ⟨i, j, h⟩
      exact ⟨i, j, i.isLt.le, i.isLt, j.isLt, by rw [vals_zero, h]⟩
  | succ t ih =>
    have hb := b.isLt
    have e : vals T (t + 1) = step r c q t (vals T t) := rfl
    rw [e, (good_vals hT t).present_step ht (by omega), ih (by omega)]

/-- A label `b` is used in `T` iff it has an outgoing arrow, in any one of the digraphs. -/
theorem used_iff {T : Filling r c q} (hT : Increasing T) {i : ℕ} (hi : i + 1 < r) (b : Fin q) :
    (∃ x y, T x y = b) ↔ ∃ d, prom T i b d := by
  have g := good_vals hT b
  rw [← present_iff hT b le_rfl]
  constructor
  · rintro ⟨x, y, _, hx, hy, h⟩
    obtain ⟨rfl, rfl⟩ := g.eq_n hx hy h
    obtain ⟨j, hj⟩ := (g.exists_cross (by omega) hi).2 h
    exact ⟨lab b (vals T b (i + 1) j), (prom_iff hT i b _).2 ⟨j, hj, rfl⟩⟩
  · rintro ⟨d, hd⟩
    obtain ⟨j, hj, _⟩ := (prom_iff hT i b d).1 hd
    exact ⟨0, 0, Nat.zero_le _, by omega, by have := hj.1.lt; omega, hj.1.start_eq⟩

end reduce

/-! ## Part 3. Row dynamics -/

/-- The value `v` occurs in row `i`. -/
def InRow (c : ℕ) (V : ℕ → ℕ → ℕ) (i v : ℕ) : Prop := ∃ y, y < c ∧ V i y = v

/-- The value `v` moves from row `i + 1` to row `i` in step `n`: the set `D` for row `i`. -/
def Dn (r c n : ℕ) (V : ℕ → ℕ → ℕ) (i v : ℕ) : Prop := ∃ j, Cross r c n V i j ∧ V (i + 1) j = v

/-- The set `U` for row `i`: values that move from row `i` to row `i - 1`; for `i = 0` the label `n`
itself if it is present. -/
def Out (r c n : ℕ) (V : ℕ → ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, v => Path r c n V 0 0 ∧ v = n
  | i + 1, v => Dn r c n V i v

section rows
variable {r c q n : ℕ} {V : ℕ → ℕ → ℕ}

theorem Good.row_lt (g : Good r c q n V) {i y z : ℕ} (hi : i < r) (h : y < z) (hz : z ≤ c) :
    V i y < V i z := by
  induction z, h using Nat.le_induction with
  | base => exact g.row i y hi hz
  | succ z hyz ih => exact (ih (by omega)).trans (g.row i z hi hz)

theorem Good.row_le (g : Good r c q n V) {i y z : ℕ} (hi : i < r) (h : y ≤ z) (hz : z ≤ c) :
    V i y ≤ V i z := by
  rcases h.lt_or_eq with h | rfl
  · exact (g.row_lt hi h hz).le
  · exact le_rfl

theorem Good.lt_of_row (g : Good r c q n V) {i y z : ℕ} (hi : i < r) (h : V i y < V i z)
    (hy : y ≤ c) : y < z := by
  by_contra h1
  have := g.row_le hi (not_lt.1 h1) hy
  omega

theorem Good.row_inj (g : Good r c q n V) {i y z : ℕ} (hi : i < r) (h : V i y = V i z)
    (hy : y ≤ c) (hz : z ≤ c) : y = z := by
  rcases lt_trichotomy y z with h1 | h1 | h1
  · have := g.row_lt hi h1 hz; omega
  · exact h1
  · have := g.row_lt hi h1 hy; omega

/-- A moving value lies strictly between the current one and the end. -/
theorem Good.dn_range (g : Good r c q n V) {i v : ℕ} (h : Dn r c n V i v) :
    n < v ∧ v < n + q ∧ i + 1 < r := by
  obtain ⟨j, hc, rfl⟩ := h
  have h1 := g.lo i j
  have h2 := g.col i j hc.1.lt.1 hc.1.lt.2
  exact ⟨by omega, g.hi _ _ hc.2.1 hc.1.lt.2, hc.2.1⟩

/-- Every label of `U` is on the path and in row `i`. -/
theorem Good.out_path (_g : Good r c q n V) {i v : ℕ} (h : Out r c n V i v) :
    ∃ y, Path r c n V i y ∧ V i y = v := by
  cases i with
  | zero => exact ⟨0, h.1, by rw [h.2]; exact h.1.start_eq⟩
  | succ i =>
    obtain ⟨j, hc, rfl⟩ := h
    exact ⟨j, Path.down _ _ hc.1 hc.2.2 hc.2.1, rfl⟩

theorem Good.out_inRow (g : Good r c q n V) {i v : ℕ} (h : Out r c n V i v) : InRow c V i v := by
  obtain ⟨y, hp, hv⟩ := g.out_path h
  exact ⟨y, hp.lt.2, hv⟩

/-- Going right along row `i` from a path cell: `z` is entered from the left, or the path leaves the
row for good before `z`. -/
theorem Good.run_right (g : Good r c q n V) {i y z : ℕ} (hp : Path r c n V i y) (h : y < z)
    (hz : z < c) :
    (∃ y', z = y' + 1 ∧ Path r c n V i y' ∧ V i z ≤ V (i + 1) y') ∨
    ∃ y1, y ≤ y1 ∧ y1 < z ∧ Cross r c n V i y1 ∧ V (i + 1) y1 < V i (y1 + 1) := by
  have aux : ∀ y0, y ≤ y0 → y0 + 1 < c → Path r c n V i y0 →
      V i (y0 + 1) ≤ V (i + 1) y0 ∨ (Cross r c n V i y0 ∧ V (i + 1) y0 < V i (y0 + 1)) := by
    intro y0 _ h0 hp0
    rcases le_or_gt (V i (y0 + 1)) (V (i + 1) y0) with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨⟨hp0, ?_, h1.le⟩, h1⟩
      by_contra h2
      have e1 := g.out (i + 1) y0 (by omega)
      have e2 := g.hi i (y0 + 1) hp0.lt.1 h0
      omega
  induction z, h using Nat.le_induction with
  | base =>
    rcases aux y le_rfl hz hp with h1 | ⟨h1, h2⟩
    · exact Or.inl ⟨y, rfl, hp, h1⟩
    · exact Or.inr ⟨y, le_rfl, by omega, h1, h2⟩
  | succ z hyz ih =>
    rcases ih (by omega) with ⟨y', rfl, hp', h'⟩ | ⟨y1, h1, h2, h3⟩
    · have hp2 := Path.right i y' hp' h' (by omega)
      rcases aux (y' + 1) (by omega) hz hp2 with h1 | ⟨h1, h2⟩
      · exact Or.inl ⟨_, rfl, hp2, h1⟩
      · exact Or.inr ⟨y' + 1, by omega, by omega, h1, h2⟩
    · exact Or.inr ⟨y1, h1, by omega, h3⟩

/-- Going left along row `i` from a path cell to the start of its interval, whose label is in `U`. -/
theorem Path.run_left {i z : ℕ} (hp : Path r c n V i z) :
    ∃ s, s ≤ z ∧ Out r c n V i (V i s) ∧
      ∀ j, s ≤ j → j < z → Path r c n V i j ∧ V i (j + 1) ≤ V (i + 1) j := by
  induction hp with
  | start h1 h2 h3 => exact ⟨0, le_rfl, ⟨Path.start h1 h2 h3, h3⟩, fun j _ h => by omega⟩
  | right x y h1 h2 h3 ih =>
    obtain ⟨s, hs, ho, hr⟩ := ih
    refine ⟨s, by omega, ho, fun j hj hj' => ?_⟩
    rcases (Nat.lt_succ_iff.1 hj').lt_or_eq with h | rfl
    · exact hr j hj h
    · exact ⟨h1, h2⟩
  | down x y h1 h2 h3 ih =>
    exact ⟨y, le_rfl, ⟨y, ⟨h1, h3, h2⟩, rfl⟩, fun j _ h => by omega⟩

/-- Everything in the row afterwards was there, entered, or is the recycled label. -/
theorem Good.new_src (g : Good r c q n V) {i v : ℕ} (hi : i < r) (hv : v < n + q)
    (h : InRow c (step r c q n V) i v) : InRow c V i v ∨ Dn r c n V i v := by
  obtain ⟨y, hy, rfl⟩ := h
  rcases g.step_src hi hy hv with ⟨_, h⟩ | ⟨_, h3, _, h⟩ | ⟨h3, h⟩
  · exact Or.inl ⟨y, hy, h.symm⟩
  · exact Or.inl ⟨y + 1, h3, h.symm⟩
  · exact Or.inr ⟨y, h3, h.symm⟩

/-- Everything in the row stays or is in `U`. -/
theorem Good.stay (g : Good r c q n V) {i v : ℕ} (hi : i < r) (h : InRow c V i v) :
    InRow c (step r c q n V) i v ∨ Out r c n V i v := by
  obtain ⟨y, hy, rfl⟩ := h
  by_cases hp : Path r c n V i y
  · rcases hp.pred g with ⟨rfl, rfl⟩ | ⟨y', rfl, hp', _, he⟩ | ⟨x', rfl, hc', he⟩
    · exact Or.inr ⟨hp, hp.start_eq⟩
    · exact Or.inl ⟨y', by omega, he⟩
    · exact Or.inr ⟨y, hc', rfl⟩
  · exact Or.inl ⟨y, hy, step_not_path hi hy hp⟩

/-- A label of the row on the path is still there afterwards iff its cell is entered from the
left. -/
theorem Good.stay_iff (g : Good r c q n V) {i z : ℕ} (hp : Path r c n V i z) :
    InRow c (step r c q n V) i (V i z) ↔
      ∃ y', z = y' + 1 ∧ Path r c n V i y' ∧ V i z ≤ V (i + 1) y' := by
  have hi := hp.lt.1
  have hz := hp.lt.2
  constructor
  · rintro ⟨w, hw, he⟩
    have hvz := g.hi i z hi hz
    rcases g.step_src hi hw (by omega) with ⟨h1, h⟩ | ⟨h1, h3, h4, h⟩ | ⟨h3, h⟩
    · obtain rfl := g.row_inj hi (h.symm.trans he) hw.le hz.le
      exact absurd hp h1
    · obtain rfl := g.row_inj hi (h.symm.trans he) h3.le hz.le
      exact ⟨w, rfl, h1, h4⟩
    · have h5 := g.row i w hi hw
      have h6 := g.col i w hi hw
      have h7 := g.lt_of_row hi (show V i w < V i z by omega) hw.le
      have h8 := h3.2.2
      have h9 : z ≤ w + 1 := by
        by_contra h10
        have := g.row_lt hi (not_le.1 h10) hz.le
        omega
      exact ⟨w, by omega, h3.1, by omega⟩
  · rintro ⟨y', rfl, hp', h⟩
    exact ⟨y', by omega, by rw [step_path hp']; exact min_eq_left h⟩

/-- An entering label that was already in the row: its old cell is just right of the entry. -/
theorem Good.dn_old (g : Good r c q n V) {i j : ℕ} (hc : Cross r c n V i j)
    (h : InRow c V i (V (i + 1) j)) :
    j + 1 < c ∧ V i (j + 1) = V (i + 1) j ∧ Path r c n V i (j + 1) := by
  obtain ⟨y, hy, he⟩ := h
  have hl := hc.1.lt
  have h1 := g.col i j hl.1 hl.2
  have h2 := g.lt_of_row hl.1 (show V i j < V i y by omega) hl.2.le
  have h3 := g.row_le hl.1 (show j + 1 ≤ y by omega) hy.le
  have h4 := hc.2.2
  have h5 : V i (j + 1) = V (i + 1) j := by omega
  exact ⟨by omega, h5, Path.right _ _ hc.1 h5.le (by omega)⟩

/-- Two entering labels, the smaller one new: a label of `U` lies strictly between. -/
theorem Good.dn_dn (g : Good r c q n V) {i d d' : ℕ} (hd : Dn r c n V i d) (hd' : Dn r c n V i d')
    (h : d < d') (hn : ¬ InRow c V i d) : ∃ u, Out r c n V i u ∧ d < u ∧ u < d' := by
  obtain ⟨y, hc, rfl⟩ := hd
  obtain ⟨y', hc', rfl⟩ := hd'
  have hl := hc.1.lt
  have hl' := hc'.1.lt
  have hyy : y < y' := by
    by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | rfl
    · have := g.row_lt hc.2.1 h2 hl.2.le; omega
    · omega
  have hlt : V (i + 1) y < V i (y + 1) := by
    rcases hc.2.2.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ⟨y + 1, by omega, h1.symm⟩ hn
  obtain ⟨s, hs, ho, hr⟩ := hc'.1.run_left
  have hsy : y < s := by
    by_contra h1
    have := (hr y (not_lt.1 h1) hyy).2
    omega
  have h1 := g.row_le hl.1 (show y + 1 ≤ s from hsy) (by omega)
  have h2 := g.row_le hl.1 hs hl'.2.le
  have h3 := g.col i y' hl'.1 hl'.2
  exact ⟨_, ho, by omega, by omega⟩

/-- **Row rule.** A label `u` of `U`, not itself entering, stays in the row iff the previous element
`p` of `U ∪ D` exists and, when it is an entering label, was already in the row. -/
theorem Good.row_rule (g : Good r c q n V) {i u : ℕ} (hu : Out r c n V i u)
    (hD : ¬ Dn r c n V i u) :
    InRow c (step r c q n V) i u ↔
      ∃ p, p < u ∧ (Out r c n V i p ∨ Dn r c n V i p) ∧
        (∀ x, p < x → x < u → ¬ Out r c n V i x ∧ ¬ Dn r c n V i x) ∧
        (Dn r c n V i p → InRow c V i p) := by
  obtain ⟨z, hp, rfl⟩ := g.out_path hu
  have hi := hp.lt.1
  have hz := hp.lt.2
  rw [g.stay_iff hp]
  constructor
  · rintro ⟨y', rfl, hp', hle⟩
    obtain ⟨s, hs, ho, hr⟩ := hp'.run_left
    have hr2 : ∀ j, s ≤ j → j < y' + 1 → V i (j + 1) ≤ V (i + 1) j := by
      intro j h1 h2
      rcases (Nat.lt_succ_iff.1 h2).lt_or_eq with h | rfl
      · exact (hr j h1 h).2
      · exact hle
    have hsu := g.row_lt hi (show s < y' + 1 by omega) hz.le
    classical
    let P : ℕ → Prop := fun p => p < V i (y' + 1) ∧ (Out r c n V i p ∨ Dn r c n V i p)
    have hP : ∃ p, P p := ⟨_, hsu, Or.inl ho⟩
    have hs0 : P (V i s) := ⟨hsu, Or.inl ho⟩
    let p := Nat.findGreatest P (V i (y' + 1))
    have hpP : P p := Nat.findGreatest_spec (P := P) hsu.le hs0
    have hge : V i s ≤ p := Nat.le_findGreatest hsu.le hs0
    refine ⟨p, hpP.1, hpP.2, fun x h1 h2 => ?_, ?_⟩
    · have := Nat.findGreatest_is_greatest (P := P) h1 h2.le
      exact not_or.1 fun h => this ⟨h2, h⟩
    · intro hd
      obtain ⟨y, hc, hv⟩ := hd
      have hly := hc.1.lt
      have h1 := hc.2.2
      have h2 := g.col i y hi hly.2
      have h3 := hpP.1
      have h4 : y < y' + 1 := g.lt_of_row hi (by omega) hly.2.le
      rw [← hv]
      by_cases h5 : s ≤ y
      · have := hr2 y h5 h4
        exact ⟨y + 1, by omega, by omega⟩
      · have := g.row_le hi (show y + 1 ≤ s by omega) (by omega)
        exact ⟨s, by omega, by omega⟩
  · rintro ⟨p, hpu, hUD, hbet, hin⟩
    obtain ⟨w, hw, hwp⟩ : ∃ w, Path r c n V i w ∧ V i w = p := by
      rcases hUD with h | h
      · exact g.out_path h
      · have h1 := hin h
        obtain ⟨y, hc, rfl⟩ := h
        obtain ⟨_, h2, h3⟩ := g.dn_old hc h1
        exact ⟨y + 1, h3, h2⟩
    have hwz : w < z := g.lt_of_row hi (by omega) hw.lt.2.le
    rcases g.run_right hw hwz hz with h | ⟨y1, h1, h2, h3, h4⟩
    · exact h
    · exfalso
      have h5 := g.row_le hi (show y1 + 1 ≤ z from h2) hz.le
      have h6 := g.row_le hi h1 h3.1.lt.2.le
      have h7 := g.col i y1 hi h3.1.lt.2
      exact (hbet (V (i + 1) y1) (by omega) (by omega)).2 ⟨y1, h3, rfl⟩

end rows

section compare
variable {r c q : ℕ}

theorem dn_iff_prom {T : Filling r c q} (hT : Increasing T) (i : ℕ) (a : Fin q) (v : ℕ) :
    Dn r c a (vals T a) i v ↔ a.val < v ∧ v < a.val + q ∧ prom T i a (lab a v) := by
  have g := good_vals hT a
  rw [prom_iff hT]
  constructor
  · intro h
    have h1 := g.dn_range h
    obtain ⟨j, hc, rfl⟩ := h
    exact ⟨h1.1, h1.2.1, j, hc, rfl⟩
  · rintro ⟨h1, h2, j, hc, h⟩
    have h3 := g.dn_range ⟨j, hc, rfl⟩
    exact ⟨j, hc, mod_inj h (by omega) (by omega)⟩

end compare

/-! ## Part 4. One step, two states: how a difference in a row moves -/

section diff
variable {r c c' q n : ℕ} {V W : ℕ → ℕ → ℕ}

theorem Good.step_le_right (g : Good r c q n V) {x y : ℕ} (hx : x < r) (hy : y < c) :
    step r c q n V x y ≤ V x (y + 1) := by
  by_cases h : Path r c n V x y
  · rw [step_path h]; exact min_le_left _ _
  · rw [step_not_path hx hy h]; exact (g.row x y hx hy).le

theorem Good.le_step_all (g : Good r c q n V) (x y : ℕ) : V x y ≤ step r c q n V x y := by
  by_cases h : x < r ∧ y < c
  · exact g.le_step h.1 h.2
  · rw [step_out h]; have := g.le_all x y; omega

/-- The interval of path cells of row `i` to the right of a path cell, up to its last cell, which
moves down only. -/
theorem Good.seg_end (g : Good r c q n V) {i : ℕ} (hi : i + 1 < r) {y : ℕ}
    (hp : Path r c n V i y) : ∃ e, y ≤ e ∧ Cross r c n V i e ∧ V (i + 1) e < V i (e + 1) ∧
      ∀ l, y ≤ l → l < e → Path r c n V i l ∧ V i (l + 1) ≤ V (i + 1) l := by
  obtain ⟨k, hk⟩ : ∃ k, k = c - y := ⟨_, rfl⟩
  induction k generalizing y with
  | zero => have := hp.lt.2; omega
  | succ k ih =>
    have hy := hp.lt.2
    rcases lt_or_ge (V (i + 1) y) (V i (y + 1)) with h | h
    · exact ⟨y, le_rfl, ⟨hp, hi, h.le⟩, h, fun l h1 h2 => by omega⟩
    · have hy' : y + 1 < c := by
        by_contra h1
        have := g.out i (y + 1) (by omega)
        have := g.hi (i + 1) y hi hy
        omega
      obtain ⟨e, h1, h2, h3, h4⟩ := ih (Path.right _ _ hp h hy') (by omega)
      refine ⟨e, by omega, h2, h3, fun l h5 h6 => ?_⟩
      rcases h5.lt_or_eq with h7 | rfl
      · exact h4 l h7 h6
      · exact ⟨hp, h⟩

/-- Lemma 1 (i): a label that only the first state has in row `i` does not leave row `i` upward. -/
theorem Good.diff_not_out (g' : Good r c' q n W) {i u : ℕ} (hu' : ¬ InRow c' W i u)
    (hU : Out r c n V i u ↔ Out r c' n W i u) : ¬ Out r c n V i u :=
  fun h => hu' (g'.out_inRow (hU.1 h))

/-- Lemma 1 (ii): if it does not enter either, the difference stays. -/
theorem Good.diff_stay (g : Good r c q n V) (g' : Good r c' q n W) {i u : ℕ} (hi : i < r)
    (h1 : n < u) (hu : InRow c V i u) (hu' : ¬ InRow c' W i u)
    (hU : ∀ v, n < v → (Out r c n V i v ↔ Out r c' n W i v))
    (hD : ∀ v, Dn r c n V i v ↔ Dn r c' n W i v) (h : ¬ Dn r c n V i u) :
    InRow c (step r c q n V) i u ∧ ¬ InRow c' (step r c' q n W) i u := by
  have h2 : u < n + q := by
    obtain ⟨y, hy, rfl⟩ := hu
    exact g.hi i y hi hy
  refine ⟨(g.stay hi hu).resolve_right (g'.diff_not_out hu' (hU u h1)), fun h3 => ?_⟩
  rcases g'.new_src hi h2 h3 with h4 | h4
  · exact hu' h4
  · exact h ((hD u).2 h4)

/-- Lemma 1 (iii): if it enters, the difference hops to the next label `w = V i K` of `U`; the cells
from the one left of `u = V i m` to the one left of `w` all move right, and none of the cells
`m, ..., K - 1` is entered from above. -/
theorem Good.diff_hop (g : Good r c q n V) (g' : Good r c' q n W) {i m : ℕ}
    (hm : m < c) (h1 : n < V i m) (hu' : ¬ InRow c' W i (V i m))
    (hU : ∀ v, n < v → (Out r c n V i v ↔ Out r c' n W i v))
    (hD : ∀ v, Dn r c n V i v ↔ Dn r c' n W i v) (h : Dn r c n V i (V i m)) :
    ∃ K, 1 ≤ m ∧ m < K ∧ K < c ∧ Out r c n V i (V i K) ∧
      (∀ l, m ≤ l + 1 → l < K → Path r c n V i l ∧ V i (l + 1) ≤ V (i + 1) l) ∧
      (∀ l, m ≤ l → l < K → ¬ Out r c n V i (V i l)) ∧
      InRow c (step r c q n V) i (V i K) ∧ ¬ InRow c' (step r c' q n W) i (V i K) := by
  classical
  have hi1 : i + 1 < r := (g.dn_range h).2.2
  have hi : i < r := by omega
  have hDu := (hD _).1 h
  -- every entering label above `u` has a label of `U` below it
  have hbet : ∀ v, Dn r c n V i v → V i m < v → ∃ w, Out r c n V i w ∧ V i m < w ∧ w < v := by
    intro v hv hlt
    obtain ⟨w, hw, h2, h3⟩ := g'.dn_dn hDu ((hD v).1 hv) hlt hu'
    exact ⟨w, (hU w (by omega)).2 hw, h2, h3⟩
  -- the cell of `u` is entered from the left
  obtain ⟨j, hc, he⟩ := h
  obtain ⟨hj, he2, hp⟩ := g.dn_old hc ⟨m, hm, he.symm⟩
  obtain rfl : j + 1 = m := g.row_inj hi (he2.trans he) hj.le hm.le
  obtain ⟨e, hme, hce, hlt, hrun⟩ := g.seg_end hi1 hp
  have hel := hce.1.lt.2
  have hy : V i (j + 1) < V (i + 1) e :=
    (g.row_le hi hme hel.le).trans_lt (g.col i e hi hel)
  have hex : ∃ w, Out r c n V i w ∧ V i (j + 1) < w := by
    obtain ⟨w, hw, h2, _⟩ := hbet _ ⟨e, hce, rfl⟩ hy
    exact ⟨w, hw, h2⟩
  obtain ⟨hwO, hwu⟩ := Nat.find_spec hex
  have hmin : ∀ x, Out r c n V i x → V i (j + 1) < x → Nat.find hex ≤ x :=
    fun x h2 h3 => Nat.find_min' hex ⟨h2, h3⟩
  generalize Nat.find hex = w at hwO hwu hmin
  have hwD : ∀ v, Dn r c n V i v → V i (j + 1) < v → w < v := by
    intro v hv h2
    obtain ⟨x, h3, h4, h5⟩ := hbet v hv h2
    exact (hmin x h3 h4).trans_lt h5
  obtain ⟨K, hKp, rfl⟩ := g.out_path hwO
  have hKc := hKp.lt.2
  have hmK : j + 1 < K := g.lt_of_row hi hwu hm.le
  have hKe : K ≤ e := by
    by_contra h2
    have h3 := g.row_le hi (show e + 1 ≤ K by omega) hKc.le
    have h4 := hwD _ ⟨e, hce, rfl⟩ hy
    omega
  have hrun' : ∀ l, j + 1 ≤ l + 1 → l < K → Path r c n V i l ∧ V i (l + 1) ≤ V (i + 1) l := by
    intro l h2 h3
    rcases (show j ≤ l by omega).lt_or_eq with h4 | rfl
    · exact hrun l h4 (by omega)
    · exact ⟨hc.1, by omega⟩
  refine ⟨K, by omega, hmK, hKc, hwO, hrun', ?_, ?_, ?_⟩
  · intro l h2 h3 ho
    rcases h2.lt_or_eq with h4 | rfl
    · have := hmin _ ho (g.row_lt hi h4 (by omega))
      have := g.row_lt hi h3 hKc.le
      omega
    · exact g'.diff_not_out hu' (hU _ h1) ho
  · obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨h2, h3⟩ := hrun' K (by omega) (by omega)
    exact ⟨K, by omega, by rw [step_path h2]; exact min_eq_left h3⟩
  · intro h2
    have hwD' : ¬ Dn r c' n W i (V i K) := fun h3 => lt_irrefl _ (hwD _ ((hD _).2 h3) hwu)
    obtain ⟨p, h3, h4, h5, h6⟩ :=
      (g'.row_rule ((hU _ (by omega)).1 hwO) hwD').1 h2
    rcases lt_trichotomy p (V i (j + 1)) with h7 | rfl | h7
    · exact (h5 _ h7 hwu).2 hDu
    · exact hu' (h6 hDu)
    · rcases h4 with h4 | h4
      · have := hmin p ((hU p (by omega)).2 h4) h7
        omega
      · have := hwD p ((hD p).2 h4) h7
        omega

end diff

/-! ## Part 5. The lock, a property of one state -/

section lock
variable {r c q n : ℕ} {V : ℕ → ℕ → ℕ}

/-- The pair `(d, u)`, in columns `k < m` of row `i + 1`, is locked: `m + g` entries of row `i` are
smaller than `u`, and row `i` shifted by `g` is still smaller than row `i + 1` in the columns
`k, ..., m - 1`. -/
structure LockAt (c : ℕ) (V : ℕ → ℕ → ℕ) (i d u k m g : ℕ) : Prop where
  km : k < m
  g1 : 1 ≤ g
  mg : m + g ≤ c
  hd : V (i + 1) k = d
  hu : V (i + 1) m = u
  below : V i (m + g - 1) < u
  above : u ≤ V i (m + g)
  shift : ∀ j, k ≤ j → j < m → V i (j + g) < V (i + 1) j

/-- `(d, u)` is locked in row `i + 1`. -/
def Lock (c : ℕ) (V : ℕ → ℕ → ℕ) (i d u : ℕ) : Prop := ∃ k m g, LockAt c V i d u k m g

theorem Good.cross_of_out (g : Good r c q n V) {i l : ℕ} (hl : l < c)
    (h : Out r c n V (i + 1) (V (i + 1) l)) : Cross r c n V i l := by
  obtain ⟨j, hc, he⟩ := h
  obtain rfl := g.row_inj hc.2.1 he hc.1.lt.2.le hl.le
  exact hc

/-- Lemma 2: a lock is created. -/
theorem Good.lock_create (g : Good r c q n V) {i k K : ℕ} (hk : 1 ≤ k) (hkK : k < K)
    (hrun : ∀ l, k ≤ l + 1 → l < K → Path r c n V (i + 1) l ∧ V (i + 1) (l + 1) ≤ V (i + 2) l)
    (hno : ∀ l, k ≤ l → l < K → ¬ Cross r c n V i l) (hK : Cross r c n V i K) :
    Lock c (step r c q n V) i (V (i + 1) k) (V (i + 1) K) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hKc := hK.1.lt.2
  have hi1 := hK.2.1
  have hi : i < r := by omega
  have hs : ∀ l, k ≤ l → l ≤ K → step r c q n V (i + 1) l = V (i + 1) (l + 1) := by
    intro l h1 h2
    obtain ⟨h3, h4⟩ := hrun l (by omega) (by omega)
    rw [step_path h3]; exact min_eq_left h4
  refine ⟨k, K, 1, by omega, le_rfl, by omega, hs k le_rfl (by omega), hs K (by omega) le_rfl,
    ?_, ?_, ?_⟩
  · exact (g.step_le_right hi (by omega)).trans_lt (g.col i (K + 1) hi hKc)
  · exact hK.step_eq.ge
  · intro j h1 h2
    rw [hs j h1 h2.le]
    by_cases hp : Path r c n V i (j + 1)
    · have h3 := g.step_le_right (x := i) (y := j + 1) hi (by omega)
      have h4 : ¬ V (i + 1) (j + 1) ≤ V i (j + 1 + 1) :=
        fun h4 => hno (j + 1) (by omega) (by omega) ⟨hp, hi1, h4⟩
      omega
    · rw [step_not_path hi (by omega) hp]
      exact g.col i (j + 1) hi (by omega)

/-- Under a lock the path of the row above turns right in the columns `k, ..., m + g - 2`. -/
theorem LockAt.turn (g : Good r c q n V) {i d u k m s : ℕ} (hi : i + 1 < r)
    (L : LockAt c V i d u k m s) {l : ℕ} (h1 : k ≤ l) (h2 : l + 1 < m + s) :
    V i (l + 1) < V (i + 1) l := by
  have := L.mg
  have := L.g1
  rcases lt_or_ge l m with h | h
  · exact (g.row_le (by omega) (by omega) (by omega)).trans_lt (L.shift l h1 h)
  · have h3 := g.row_le (i := i) (by omega) (show l + 1 ≤ m + s - 1 by omega) (by omega)
    have h4 := g.row_le hi h (by omega)
    have h5 := L.below
    have h6 := L.hu
    omega

/-- Lemma 3 (i): if `u` does not leave upward, no cell between `d` and `u` is entered from above. -/
theorem LockAt.no_cross (g : Good r c q n V) {i d u k m s : ℕ} (hi : i + 1 < r)
    (L : LockAt c V i d u k m s) (hu : ¬ Cross r c n V i m) {l : ℕ} (h1 : k ≤ l) (h2 : l ≤ m) :
    ¬ Cross r c n V i l := by
  intro hc
  have := L.g1
  rcases h2.lt_or_eq with h | rfl
  · have h3 := L.turn g hi h1 (by omega)
    have h4 := hc.2.2
    omega
  · exact hu hc

/-- Lemma 3 (i), continued: a path cell of row `i + 1` that is not to the right of `u` is reached by
moving right through all cells from the one left of `d` on. -/
theorem LockAt.run (g : Good r c q n V) {i d u k m s : ℕ} (hi : i + 1 < r)
    (L : LockAt c V i d u k m s) (hu : ¬ Cross r c n V i m) {l : ℕ} (h2 : l ≤ m)
    (hp : Path r c n V (i + 1) l) :
    1 ≤ k ∧ ∀ j, k ≤ j + 1 → j < l → Path r c n V (i + 1) j ∧ V (i + 1) (j + 1) ≤ V (i + 2) j := by
  obtain ⟨z, h3, h4, h5⟩ := hp.run_left
  have hz : z < k := by
    by_contra h6
    exact L.no_cross g hi hu (not_lt.1 h6) (by omega)
      (g.cross_of_out (by have := hp.lt.2; omega) h4)
  exact ⟨by omega, fun j h6 h7 => h5 j (by omega) h7⟩

/-- Lemma 3 (ii): the lock persists. -/
theorem LockAt.next (g : Good r c q n V) {i d u k m s : ℕ} (hi : i + 1 < r)
    (L : LockAt c V i d u k m s) (hu : ¬ Cross r c n V i m) :
    Lock c (step r c q n V) i d u := by
  have hi0 : i < r := by omega
  have hrun := fun {l} => L.run g hi hu (l := l)
  have hturn := fun {l} => L.turn g hi (l := l)
  obtain ⟨km, g1, mg, hd, hu', below, above, shift⟩ := L
  have hR : ∀ l, l < c → step r c q n V i l ≤ V i (l + 1) := fun l h => g.step_le_right hi0 h
  have hle := g.le_step_all
  -- the three possibilities for row `i + 1`
  have row : (∀ l, k ≤ l → l ≤ m → step r c q n V (i + 1) l = V (i + 1) l) ∨
      (1 ≤ k ∧ step r c q n V (i + 1) (k - 1) = V (i + 1) k ∧
        step r c q n V (i + 1) m = V (i + 1) m) ∨
      (1 ≤ k ∧ ∀ l, k ≤ l + 1 → l < m → step r c q n V (i + 1) l = V (i + 1) (l + 1)) := by
    have hs : ∀ l, Path r c n V (i + 1) l ∧ V (i + 1) (l + 1) ≤ V (i + 2) l →
        step r c q n V (i + 1) l = V (i + 1) (l + 1) := by
      intro l h
      rw [step_path h.1]; exact min_eq_left h.2
    by_cases hm : Path r c n V (i + 1) m
    · obtain ⟨h1, h2⟩ := hrun le_rfl hm
      exact Or.inr (Or.inr ⟨h1, fun l h3 h4 => hs l (h2 l h3 h4)⟩)
    by_cases hk : Path r c n V (i + 1) k
    · obtain ⟨h1, h2⟩ := hrun km.le hk
      have h3 := hs (k - 1) (h2 (k - 1) (by omega) (by omega))
      rw [show k - 1 + 1 = k by omega] at h3
      exact Or.inr (Or.inl ⟨h1, h3, step_not_path hi (by omega) hm⟩)
    · refine Or.inl fun l h1 h2 => step_not_path hi (by omega) fun hp => ?_
      rcases h1.lt_or_eq with h3 | rfl
      · exact hk ((hrun h2 hp).2 k (by omega) h3).1
      · exact hk hp
  by_cases ht : ∃ l, k ≤ l ∧ l < m + s ∧ Path r c n V i l
  · -- the path of row `i` meets the columns `k, ..., m + s - 1`
    obtain ⟨l0, h1, h2, h3⟩ := ht
    have hp : ∀ l, l0 ≤ l → l < m + s → Path r c n V i l := by
      intro l h4
      induction l, h4 using Nat.le_induction with
      | base => exact fun _ => h3
      | succ l h5 ih =>
        intro h6
        exact Path.right _ _ (ih (by omega)) (hturn (by omega) h6).le (by omega)
    have hs2 : 2 ≤ s := by
      by_contra h4
      obtain rfl : s = 1 := by omega
      exact hu ⟨hp m (by omega) (by omega), hi, by omega⟩
    have habove : u ≤ step r c q n V i (m + s - 1) := by
      rw [step_path (hp _ (by omega) (by omega))]
      refine le_min ?_ ?_
      · rwa [show m + s - 1 + 1 = m + s by omega]
      · rw [← hu']; exact g.row_le hi (by omega) (by omega)
    have hbelow : step r c q n V i (m + s - 2) < u := by
      have := hR (m + s - 2) (by omega)
      rw [show m + s - 2 + 1 = m + s - 1 by omega] at this
      omega
    rcases row with h | ⟨hk, h, h'⟩ | ⟨hk, h⟩
    · refine ⟨k, m, s - 1, km, by omega, by omega, by rw [h k le_rfl km.le, hd],
        by rw [h m km.le le_rfl, hu'], ?_, ?_, fun j h4 h5 => ?_⟩
      · rwa [show m + (s - 1) - 1 = m + s - 2 by omega]
      · rwa [show m + (s - 1) = m + s - 1 by omega]
      · have h6 := hR (j + (s - 1)) (by omega)
        rw [show j + (s - 1) + 1 = j + s by omega] at h6
        exact (h6.trans_lt (shift j h4 h5)).trans_le (hle _ _)
    · refine ⟨k - 1, m, s - 1, by omega, by omega, by omega, by rw [h, hd], by rw [h', hu'],
        ?_, ?_, fun j h4 h5 => ?_⟩
      · rwa [show m + (s - 1) - 1 = m + s - 2 by omega]
      · rwa [show m + (s - 1) = m + s - 1 by omega]
      · have h6 := hR (j + (s - 1)) (by omega)
        rw [show j + (s - 1) + 1 = j + s by omega] at h6
        rcases h4.lt_or_eq with h7 | rfl
        · exact (h6.trans_lt (shift j (by omega) h5)).trans_le (hle _ _)
        · rw [h]
          have h7 := shift k le_rfl km
          have h8 := g.row_le hi0 (show k - 1 + s ≤ k + s by omega) (by omega)
          omega
    · refine ⟨k - 1, m - 1, s, by omega, g1, by omega, ?_, ?_, ?_, ?_, fun j h4 h5 => ?_⟩
      · rw [h (k - 1) (by omega) (by omega), show k - 1 + 1 = k by omega, hd]
      · rw [h (m - 1) (by omega) (by omega), show m - 1 + 1 = m by omega, hu']
      · rwa [show m - 1 + s - 1 = m + s - 2 by omega]
      · rwa [show m - 1 + s = m + s - 1 by omega]
      · rw [h j (by omega) (by omega)]
        have h6 := hR (j + s) (by omega)
        have h7 := shift (j + 1) (by omega) (by omega)
        rw [show j + 1 + s = j + s + 1 by omega] at h7
        omega
  · have hn : ∀ l, k ≤ l → l < m + s → step r c q n V i l = V i l := fun l h1 h2 =>
      step_not_path hi0 (by omega) fun h3 => ht ⟨l, h1, h2, h3⟩
    have habove : u ≤ step r c q n V i (m + s) := above.trans (hle _ _)
    have hbelow : step r c q n V i (m + s - 1) < u := by rwa [hn _ (by omega) (by omega)]
    rcases row with h | ⟨hk, h, h'⟩ | ⟨hk, h⟩
    · refine ⟨k, m, s, km, g1, mg, by rw [h k le_rfl km.le, hd],
        by rw [h m km.le le_rfl, hu'], hbelow, habove, fun j h4 h5 => ?_⟩
      rw [hn _ (by omega) (by omega)]
      exact (shift j h4 h5).trans_le (hle _ _)
    · refine ⟨k - 1, m, s, by omega, g1, mg, by rw [h, hd], by rw [h', hu'], hbelow, habove,
        fun j h4 h5 => ?_⟩
      rw [hn _ (by omega) (by omega)]
      rcases h4.lt_or_eq with h7 | rfl
      · exact (shift j (by omega) h5).trans_le (hle _ _)
      · rw [h]
        have h7 := shift k le_rfl km
        have h8 := g.row_le hi0 (show k - 1 + s ≤ k + s by omega) (by omega)
        omega
    · refine ⟨k - 1, m - 1, s + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
        fun j h4 h5 => ?_⟩
      · rw [h (k - 1) (by omega) (by omega), show k - 1 + 1 = k by omega, hd]
      · rw [h (m - 1) (by omega) (by omega), show m - 1 + 1 = m by omega, hu']
      · rwa [show m - 1 + (s + 1) - 1 = m + s - 1 by omega]
      · rwa [show m - 1 + (s + 1) = m + s by omega]
      · rw [h j (by omega) (by omega), hn _ (by omega) (by omega)]
        have h7 := shift (j + 1) (by omega) (by omega)
        rwa [show j + 1 + s = j + (s + 1) by omega] at h7

end lock

/-! ## Part 6. The theorems -/

section final
variable {r c c' q : ℕ}

/-- Equal arrows out of `a` mean equal sets of moving labels in step `a`; the numbers of columns may
differ. -/
theorem dn_congr' {T : Filling r c q} {T' : Filling r c' q} (hT : Increasing T)
    (hT' : Increasing T') {i : ℕ} {a : Fin q} (h : ∀ b, prom T i a b ↔ prom T' i a b) (v : ℕ) :
    Dn r c a (vals T a) i v ↔ Dn r c' a (vals T' a) i v := by
  rw [dn_iff_prom hT, dn_iff_prom hT', h]

/-- Theorem A in the model: follow a difference `d` in row `i` for `t ≤ d` steps. It is carried by a
label `u ≥ d`, and from its first hop on `(d, u)` is locked. -/
theorem diff_follow {T : Filling r c q} {T' : Filling r c' q} (hT : Increasing T)
    (hT' : Increasing T') {i d : ℕ} (hi : i < r) (hd : d < q)
    (h : ∀ i (a b : Fin q), a.val < d → (prom T i a b ↔ prom T' i a b))
    (h0 : InRow c (vals T 0) i d) (h0' : ¬ InRow c' (vals T' 0) i d) {t : ℕ} (ht : t ≤ d) :
    ∃ u, d ≤ u ∧ InRow c (vals T t) i u ∧ ¬ InRow c' (vals T' t) i u ∧
      (u = d ∨ ∃ i', i = i' + 1 ∧ Lock c (vals T t) i' d u) := by
  induction t with
  | zero => exact ⟨d, le_rfl, h0, h0', Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨u, hdu, hu, hu', hL⟩ := ih (by omega)
    have g := good_vals hT t
    have g' := good_vals hT' t
    have hD : ∀ i v, Dn r c t (vals T t) i v ↔ Dn r c' t (vals T' t) i v := fun i v =>
      dn_congr' hT hT' (a := ⟨t, by omega⟩) (fun b => h i _ b ht) v
    have hU : ∀ v, t < v → (Out r c t (vals T t) i v ↔ Out r c' t (vals T' t) i v) := by
      intro v hv
      cases i with
      | zero => exact ⟨fun h => by have := h.2; omega, fun h => by have := h.2; omega⟩
      | succ i => exact hD i v
    have hnO := g'.diff_not_out hu' (hU u (by omega))
    show ∃ u, d ≤ u ∧ InRow c (step r c q t (vals T t)) i u ∧
      ¬ InRow c' (step r c' q t (vals T' t)) i u ∧
      (u = d ∨ ∃ i', i = i' + 1 ∧ Lock c (step r c q t (vals T t)) i' d u)
    by_cases hDu : Dn r c t (vals T t) i u
    · -- a hop
      obtain ⟨m, hm, rfl⟩ := hu
      obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        g.diff_hop g' hm (by omega) hu' hU (hD i) hDu
      refine ⟨_, hdu.trans (g.row_lt hi h2 h3.le).le, h7, h8, Or.inr ?_⟩
      cases i with
      | zero =>
        have := h4.2
        have := g.row_lt hi h2 h3.le
        omega
      | succ i =>
        refine ⟨i, rfl, ?_⟩
        have hcK := g.cross_of_out h3 h4
        have hno : ∀ l, m ≤ l → l < K → ¬ Cross r c t (vals T t) i l :=
          fun l h9 h10 h11 => h6 l h9 h10 ⟨l, h11, rfl⟩
        rcases hL with hL | ⟨i', hi', k, m', s, L⟩
        · rw [← hL]
          exact g.lock_create h1 h2 h5 hno hcK
        · obtain rfl : i = i' := by omega
          have hmg := L.mg
          have hg1 := L.g1
          obtain rfl : m' = m := g.row_inj hi L.hu (by omega) hm.le
          have hum : ¬ Cross r c t (vals T t) i m' := hno m' le_rfl h2
          have hkm := L.km
          obtain ⟨h9, h10⟩ := L.run g hi hum le_rfl (h5 m' (by omega) h2).1
          rw [← L.hd]
          refine g.lock_create h9 (by omega) (fun l h11 h12 => ?_) (fun l h11 h12 => ?_) hcK
          · rcases lt_or_ge l m' with h13 | h13
            · exact h10 l h11 h13
            · exact h5 l (by omega) h12
          · rcases lt_or_ge l m' with h13 | h13
            · exact L.no_cross g hi hum h11 h13.le
            · exact hno l h13 h12
    · -- no hop
      obtain ⟨h1, h2⟩ := g.diff_stay g' hi (by omega) hu hu' hU (hD i) hDu
      refine ⟨u, hdu, h1, h2, ?_⟩
      rcases hL with hL | ⟨i', rfl, k, m, s, L⟩
      · exact Or.inl hL
      · refine Or.inr ⟨i', rfl, L.next g hi fun hc => hnO ⟨m, hc, L.hu⟩⟩

/-- **Theorem A.** If the digraphs agree in the arrows out of the labels below `b`, a label `b` in
row `x` of `T` but not of `T'` does not occur in `T'` at all. -/
theorem not_used_of_diff {T : Filling r c q} {T' : Filling r c' q} (hT : Increasing T)
    (hT' : Increasing T') {b : Fin q}
    (h : ∀ i (a d : Fin q), a < b → (prom T i a d ↔ prom T' i a d)) {x : Fin r}
    (hx : ∃ y, T x y = b) (hx' : ¬ ∃ y, T' x y = b) : ¬ ∃ x' y', T' x' y' = b := by
  have key : ∀ {c : ℕ} (S : Filling r c q), InRow c (vals S 0) x b ↔ ∃ y, S x y = b := by
    intro c S
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hy⟩, Fin.ext (by rw [← he]; exact (vals_zero S x ⟨y, hy⟩).symm)⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, y.isLt, by rw [← hy]; exact vals_zero S x y⟩
  have g := good_vals hT b
  obtain ⟨u, _, hu, hu', hL⟩ := diff_follow hT hT' x.isLt b.isLt h ((key T).2 hx)
    (fun h1 => hx' ((key T').1 h1)) le_rfl
  rcases hL with rfl | ⟨i', hi', k, m, s, L⟩
  · obtain ⟨y, hy, he⟩ := hu
    have hx0 := (g.eq_n x.isLt hy he).1
    intro h1
    obtain ⟨x', y', _, h2, h3, h4⟩ := (present_iff hT' b le_rfl).2 h1
    obtain ⟨rfl, rfl⟩ := (good_vals hT' b).eq_n h2 h3 h4
    exact hu' ⟨0, h3, by rw [hx0]; exact h4⟩
  · have := x.isLt
    have := L.mg
    have := L.km
    have := g.eq_n (by omega) (by omega) L.hd
    omega

/-- **The prefix theorem.** Suppose that the promotion digraphs of `T` and `T'` agree in all arrows out
of the first `n` labels (the labels of value `< n`; the paper's labels `1, ..., n`). Then each of these
labels lies in the same rows of `T` and of `T'`, and so does the next label (value `n`; the paper's
label `n + 1`) if it occurs in both tableaux or in neither. -/
theorem prefix_rows (r c c' q : ℕ) (hr : 2 ≤ r) (T : Filling r c q) (T' : Filling r c' q)
    (hT : Increasing T) (hT' : Increasing T') (n : ℕ)
    (h : ∀ (i : ℕ) (a b : Fin q), a.val < n → (prom T i a b ↔ prom T' i a b)) (b : Fin q)
    (hb : b.val < n ∨ b.val = n ∧ ((∃ x y, T x y = b) ↔ ∃ x y, T' x y = b)) (x : Fin r) :
    (∃ y, T x y = b) ↔ ∃ y', T' x y' = b := by
  have hused : (∃ x y, T x y = b) ↔ ∃ x y, T' x y = b := by
    rcases hb with hb | hb
    · rw [used_iff hT (by omega : 0 + 1 < r), used_iff hT' (by omega : 0 + 1 < r)]
      exact exists_congr fun d => h 0 b d hb
    · exact hb.2
  have hbn : b.val ≤ n := by omega
  constructor
  · intro h1
    by_contra h2
    exact not_used_of_diff hT hT' (fun i a d ha => h i a d (lt_of_lt_of_le ha hbn)) h1 h2
      (hused.1 ⟨x, h1⟩)
  · intro h1
    by_contra h2
    exact not_used_of_diff hT' hT (fun i a d ha => (h i a d (lt_of_lt_of_le ha hbn)).symm) h1 h2
      (hused.2 ⟨x, h1⟩)

/-- Conjecture 3.28 for at least two rows. -/
theorem main : ∀ (r c c' q : ℕ), 2 ≤ r → ∀ (T : Filling r c q) (T' : Filling r c' q),
    Increasing T → Increasing T' → (∀ i a b, prom T i a b ↔ prom T' i a b) →
    c = c' ∧ ∀ (i : Fin r) (j : Fin c) (j' : Fin c'), j.val = j'.val → T i j = T' i j' := by
  intro r c c' q hr T T' hT hT' h
  have hrow : ∀ x, Set.range (T x) = Set.range (T' x) := fun x => Set.ext fun b =>
    prefix_rows r c c' q hr T T' hT hT' q (fun i a b _ => h i a b) b (Or.inl b.isLt) x
  obtain rfl : c = c' := by
    have h2 := congrArg Set.ncard (hrow ⟨0, by omega⟩)
    rwa [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ (hT.1 _).injective,
      Set.ncard_image_of_injective _ (hT'.1 _).injective, Set.ncard_univ, Set.ncard_univ,
      Nat.card_fin, Nat.card_fin] at h2
  refine ⟨rfl, fun i j j' hj => ?_⟩
  rw [Fin.ext hj, (StrictMono.range_inj_of_wellFoundedLT (hT.1 i) (hT'.1 i)).1 (hrow i)]

end final

end OMA.S_arxiv_2508_10969_c2

#print axioms OMA.S_arxiv_2508_10969_c2.prefix_rows
#print axioms OMA.S_arxiv_2508_10969_c2.main
