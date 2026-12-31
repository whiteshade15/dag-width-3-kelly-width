/-
Lower bound of Theorem 2: every elimination order of the 12-vertex digraph W has a vertex of cost at least 5.
Vertices: s_i = i, a_i = 3+i, u_i = 6+2i, v_i = 7+2i (i = 0,1,2).  Lean 4 core only, no Mathlib, no native_decide.
-/
namespace KellyW
abbrev V := Fin 12

/-- edges of W, copied from the README -/
def adj (x y : V) : Bool :=
  let i := x.val; let j := y.val
  if i < 3 then i != j
  else if i < 6 then j == (i - 3 + 1) % 3 || j == 3 + (i - 3 + 1) % 3
  else
    let k := (i - 6) / 2
    j == k || j == 3 + k || j == 3 + (k + 2) % 3 || (j != i && 6 ≤ j && (j - 6) / 2 == k)

/-- `Sees D v y`: there is a walk from v to y whose inner vertices are all in D -/
inductive Sees (D : List V) (v : V) : V → Prop
  | base {y} : adj v y = true → Sees D v y
  | step {x y} : Sees D v x → x ∈ D → adj x y = true → Sees D v y

def all12 : List V := [0,1,2,3,4,5,6,7,8,9,10,11]

/-- out-neighbourhoods as bit masks -/
def nb (x : V) : Nat := [4094,4093,4091,18,36,9,169,105,538,282,2100,1076].getD x.val 0

theorem nb_ok : ∀ x y : V, (nb x).testBit y.val = adj x y := by decide

def grow (m s : Nat) : Nat := all12.foldl (fun t x => if m.testBit x.val && s.testBit x.val then t ||| nb x else t) s
def closure (m : Nat) (v : V) : Nat := grow m (grow m (grow m (grow m (nb v))))
def seen (m : Nat) (v : V) : List V :=
  all12.filter fun y => (closure m v).testBit y.val && !m.testBit y.val && y != v

def R : List Nat := [0,8,16,24,32,40,48,56,96,104,112,120,160,168,176,184,224,232,240,248,264,280,296,312,360,376,424,440,488,504,520,536,552,568,616,632,680,696,744,760,776,792,808,824,872,888,936,952,1000,1016,1040,1048,1072,1080,1136,1144,1200,1208,1264,1272,1304,1336,1560,1592,1816,1848,2064,2072,2096,2104,2160,2168,2224,2232,2288,2296,2328,2360,2584,2616,2840,2872,3088,3096,3120,3128,3184,3192,3248,3256,3312,3320,3352,3384,3608,3640,3864,3896]

theorem step_ok : (R.all fun m => all12.all fun v =>
    m.testBit v.val || decide (4 ≤ (seen m v).length) || R.contains (m ||| 1 <<< v.val)) = true := by decide

theorem grow_sound (D : List V) (m s : Nat) (v : V) (hm : ∀ x : V, m.testBit x.val = true → x ∈ D)
    (hs : ∀ y : V, s.testBit y.val = true → Sees D v y) :
    ∀ y : V, (grow m s).testBit y.val = true → Sees D v y := by
  have key : ∀ (l : List V) (t : Nat), (∀ y : V, t.testBit y.val = true → Sees D v y) →
      ∀ y : V, (l.foldl (fun t x => if m.testBit x.val && s.testBit x.val then t ||| nb x else t) t).testBit y.val = true
        → Sees D v y := by
    intro l
    induction l with
    | nil => intro t ht y hy; exact ht y hy
    | cons x l ih =>
      intro t ht
      apply ih
      intro y hy
      dsimp only at hy
      by_cases h : (m.testBit x.val && s.testBit x.val) = true
      · rw [if_pos h, Nat.testBit_or, Bool.or_eq_true] at hy
        rw [Bool.and_eq_true] at h
        cases hy with
        | inl h1 => exact ht y h1
        | inr h1 => rw [nb_ok] at h1; exact Sees.step (hs x h.2) (hm x h.1) h1
      · rw [if_neg h] at hy; exact ht y hy
  exact key all12 s hs

theorem closure_sound (D : List V) (m : Nat) (v : V) (hm : ∀ x : V, m.testBit x.val = true → x ∈ D) :
    ∀ y : V, (closure m v).testBit y.val = true → Sees D v y := by
  unfold closure
  iterate 4 apply grow_sound D m _ v hm
  intro y hy; rw [nb_ok] at hy; exact Sees.base hy

/-- cost of v is at least 5: at least four live vertices other than v are seen -/
def Costly (D : List V) (v : V) : Prop :=
  ∃ ys : List V, ys.Nodup ∧ 4 ≤ ys.length ∧ ∀ y ∈ ys, y ∉ D ∧ y ≠ v ∧ Sees D v y

theorem bit_ok : ∀ v x : V, ((1 <<< v.val).testBit x.val = true) ↔ x = v := by decide

theorem all12_nodup : all12.Nodup := by decide
theorem mem_all12 : ∀ v : V, v ∈ all12 := by decide

theorem run : ∀ (rest D : List V) (m : Nat), m ∈ R → (∀ x : V, m.testBit x.val = true ↔ x ∈ D) →
    (D ++ rest).Nodup →
    (∃ D' v r', D ++ rest = D' ++ v :: r' ∧ Costly D' v) ∨
    (∃ m' ∈ R, ∀ x : V, m'.testBit x.val = true ↔ x ∈ D ++ rest) := by
  intro rest
  induction rest with
  | nil => intro D m hm h _; right; exact ⟨m, hm, by simpa using h⟩
  | cons v r ih =>
    intro D m hm h hn
    have hv : v ∉ D := by
      intro hvD
      exact (List.pairwise_append.1 hn).2.2 v hvD v (List.mem_cons_self v r) rfl
    have hs := step_ok
    rw [List.all_eq_true] at hs
    have hs := hs m hm
    rw [List.all_eq_true] at hs
    have hs := hs v (mem_all12 v)
    rw [Bool.or_eq_true, Bool.or_eq_true] at hs
    rcases hs with (h1 | h1) | h1
    · exact absurd ((h v).1 h1) hv
    · left
      refine ⟨D, v, r, rfl, seen m v, List.Nodup.sublist (List.filter_sublist _) all12_nodup, of_decide_eq_true h1, ?_⟩
      intro y hy
      have hy := (List.mem_filter.1 hy).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hy
      refine ⟨?_, hy.2, closure_sound D m v (fun x hx => (h x).1 hx) y hy.1.1⟩
      intro hD
      have := (h y).2 hD
      rw [hy.1.2] at this; cases this
    · have hmem : (m ||| 1 <<< v.val) ∈ R := by simpa using h1
      have h' : ∀ x : V, (m ||| 1 <<< v.val).testBit x.val = true ↔ x ∈ D ++ [v] := by
        intro x
        rw [Nat.testBit_or, Bool.or_eq_true, h x, List.mem_append, List.mem_singleton]
        rw [bit_ok v x]
      have := ih (D ++ [v]) _ hmem h' (by simpa using hn)
      simpa using this

/-- Every enumeration of all vertices of W without repetition contains a vertex of cost at least 5. -/
theorem kelly_lower (l : List V) (hn : l.Nodup) (hall : ∀ x : V, x ∈ l) :
    ∃ D v r, l = D ++ v :: r ∧ Costly D v := by
  have h0 : (0 : Nat) ∈ R := by decide
  rcases run l [] 0 h0 (by intro x; simp) (by simpa using hn) with h | ⟨m, hm, h⟩
  · simpa using h
  · exfalso
    have hno : (R.all fun m => all12.any fun x => !m.testBit x.val) = true := by decide
    rw [List.all_eq_true] at hno
    have := hno m hm
    rw [List.any_eq_true] at this
    obtain ⟨x, _, hx⟩ := this
    have hx' := (h x).2 (by simpa using hall x)
    rw [hx'] at hx; cases hx

#print axioms kelly_lower
end KellyW
