/- Verified upper bounds for cliques from independent covers and vertex splits. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace PackingFive

abbrev V := ℤ × ℤ × ℤ × ℤ × ℤ

def vec (f : Fin 5 → ℤ) : V := (f 0, f 1, f 2, f 3, f 4)

theorem vec_injective : Function.Injective vec := by
  intro f g h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun v : V => v.2.1) h
  · exact congrArg (fun v : V => v.2.2.1) h
  · exact congrArg (fun v : V => v.2.2.2.1) h
  · exact congrArg (fun v : V => v.2.2.2.2) h

def coord (v : V) : List ℤ := [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]

def diff (a b : V) : V :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2.1 - b.2.2.2.1,
    a.2.2.2.2 - b.2.2.2.2)

def fits (d : V) (scale : ℤ) : Bool :=
  ((coord d).all fun x => x % scale == 0) &&
    (((coord d).all fun x => decide (-scale ≤ x)) ||
      ((coord d).all fun x => decide (x ≤ scale)))

def compatible (a b : V) : Bool :=
  let d := diff a b
  fits d 1 || fits d 2 || fits d 4

theorem compatible_of_pair (x y : Fin 5 → ℤ) (j : ℕ) (z : Fin 5 → ℤ)
    (hj : j ≤ 2) (hz : (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1))
    (hxy : ∀ i, x i - y i = (2 : ℤ) ^ j * z i) :
    compatible (vec x) (vec y) = true := by
  have hf : fits (diff (vec x) (vec y)) ((2 : ℤ) ^ j) = true := by
    simp only [fits, diff, coord, vec, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [hxy, Int.mul_emod_right, and_self, true_and]
    have hp : 0 ≤ (2 : ℤ) ^ j := by positivity
    rcases hz with lower | upper
    · left
      have bound (i : Fin 5) : -((2 : ℤ) ^ j) ≤ (2 : ℤ) ^ j * z i := by
        simpa using mul_le_mul_of_nonneg_left (lower i) hp
      exact ⟨bound 0, bound 1, bound 2, bound 3, bound 4⟩
    · right
      have bound (i : Fin 5) : (2 : ℤ) ^ j * z i ≤ (2 : ℤ) ^ j := by
        simpa using mul_le_mul_of_nonneg_left (upper i) hp
      exact ⟨bound 0, bound 1, bound 2, bound 3, bound 4⟩
  interval_cases j <;> simp_all [compatible]

def Clique (edge : Nat → Nat → Bool) (C : Finset Nat) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → edge x y = true

theorem Clique.mono {edge : Nat → Nat → Bool} {C D : Finset Nat}
    (h : Clique edge C) (hsub : D ⊆ C) : Clique edge D :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

def independent (edge : Nat → Nat → Bool) (color : List Nat) : Bool :=
  color.all fun x => color.all fun y => (x == y) || !edge x y

theorem card_of_cover (edge : Nat → Nat → Bool) (colors : List (List Nat))
    (hc : colors.all (independent edge) = true) (C : Finset Nat) (hC : Clique edge C)
    (hcov : ∀ x ∈ C, ∃ color ∈ colors, x ∈ color) : C.card ≤ colors.length := by
  induction colors generalizing C with
  | nil =>
    have empty : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hcov)
    simp [empty]
  | cons color rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    let inside := C.filter fun x => x ∈ color
    let outside := C.filter fun x => x ∉ color
    have hInside : inside.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have row := List.all_eq_true.mp hc.1 x hx'.2
      have entry := List.all_eq_true.mp row y hy'.2
      simp [hne, hC x hx'.1 y hy'.1 hne] at entry
    have hOutside : outside.card ≤ rest.length := ih hc.2 outside
      (hC.mono (Finset.filter_subset _ _)) (by
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
        obtain ⟨cl, hm, hcl⟩ := hcov x hx₁
        rcases List.mem_cons.mp hm with rfl | hr
        · exact False.elim (hx₂ hcl)
        · exact ⟨cl, hr, hcl⟩)
    have partition : inside.card + outside.card = C.card :=
      Finset.card_filter_add_card_filter_not _
    simp only [List.length_cons]
    omega

inductive Tree where
  | cover (colors : List (List Nat))
  | split (v : Nat) (excluded included : Tree)

def verify (edge : Nat → Nat → Bool) (vertices : List Nat) (budget : Nat) : Tree → Bool
  | .cover colors =>
    decide (colors.length ≤ budget) &&
      vertices.all (fun v => colors.any (fun color => color.contains v)) &&
      colors.all (independent edge)
  | .split v excluded included =>
    match budget with
    | 0 => false
    | n + 1 =>
      let rest := vertices.filter (· != v)
      verify edge rest (n + 1) excluded &&
        verify edge (rest.filter (edge v)) n included

theorem verify_sound (edge : Nat → Nat → Bool) (t : Tree)
    (vertices : List Nat) (budget : Nat) (hv : verify edge vertices budget t = true)
    (C : Finset Nat) (hc : Clique edge C) (hs : ∀ x ∈ C, x ∈ vertices) :
    C.card ≤ budget := by
  induction t generalizing vertices budget C with
  | cover colors =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    refine (card_of_cover edge colors hv.2 C hc ?_).trans hv.1.1
    intro x hx
    have cover := List.all_eq_true.mp hv.1.2 x (hs x hx)
    simpa [List.any_eq_true, List.contains_iff_mem] using cover
  | split v excluded included omit_ih include_ih =>
    cases budget with
    | zero => simp [verify] at hv
    | succ n =>
      simp only [verify, Bool.and_eq_true] at hv
      by_cases hm : v ∈ C
      · have er : C.erase v ⊆ C := Finset.erase_subset _ _
        have bound := include_ih _ _ hv.2 (C.erase v) (hc.mono er) (by
          intro x hx
          obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hx
          simp [hs x hin, hne, hc v hm x hin (Ne.symm hne)])
        have he := Finset.card_erase_add_one hm
        omega
      · exact omit_ih _ _ hv.1 C hc (by
          intro x hx
          have hne : x ≠ v := fun eq => hm (eq ▸ hx)
          simp [hs x hx, hne])

end PackingFive
