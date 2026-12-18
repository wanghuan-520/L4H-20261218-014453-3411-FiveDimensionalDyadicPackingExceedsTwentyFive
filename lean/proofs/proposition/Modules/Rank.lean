import RadiusPacked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PackingFive

def rankVec (v : V) : Nat :=
  (coord v).map (fun z => 8 ^ z.natAbs) |>.sum

def rankFun (v : Fin 5 → ℤ) : Nat := ∑ i, 8 ^ (v i).natAbs

theorem rankVec_eq (v : Fin 5 → ℤ) : rankVec (vec v) = rankFun v := by
  simp [rankVec, rankFun, vec, coord, Fin.sum_univ_succ]

def transport (e : Fin 5 ≃ Fin 5) (negative : Bool) (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  fun i => if negative then -v (e i) else v (e i)

theorem transport_injective (e : Fin 5 ≃ Fin 5) (negative : Bool) :
    Function.Injective (transport e negative) := by
  intro x y h
  funext i
  have hi := congrFun h (e.symm i)
  cases negative <;> simpa [transport] using hi

theorem rank_transport (e : Fin 5 ≃ Fin 5) (negative : Bool) (v : Fin 5 → ℤ) :
    rankFun (transport e negative v) = rankFun v := by
  have h := Equiv.sum_comp e (fun i => 8 ^ (v i).natAbs)
  cases negative <;> simpa [rankFun, transport] using h

theorem transport_sub (e : Fin 5 ≃ Fin 5) (negative : Bool) (a b : Fin 5 → ℤ) :
    transport e negative (a - b) = transport e negative a - transport e negative b := by
  funext i
  cases negative <;> simp [transport, neg_sub, sub_eq_add_neg, add_comm]

theorem diff_vec (a b : Fin 5 → ℤ) : diff (vec a) (vec b) = vec (a - b) := rfl

theorem pair_transport {x y z : Fin 5 → ℤ} (e : Fin 5 ≃ Fin 5) (negative : Bool) (j : Nat)
    (h : ∀ i, x i - y i = (2 : ℤ) ^ j * z i)
    (hs : ∑ i, z i = 0) (hu : (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1)) :
    (∑ i, (transport e negative z) i = 0) ∧
    ((∀ i, -1 ≤ transport e negative z i) ∨ (∀ i, transport e negative z i ≤ 1)) ∧
    (∀ i, transport e negative x i - transport e negative y i =
      (2 : ℤ) ^ j * transport e negative z i) := by
  have total := (Equiv.sum_comp e z).trans hs
  cases negative
  · exact ⟨by simpa [transport] using total, hu.elim
      (fun h₁ => Or.inl fun i => by simpa [transport] using h₁ (e i))
      (fun h₂ => Or.inr fun i => by simpa [transport] using h₂ (e i)),
      fun i => by simpa [transport] using h (e i)⟩
  · refine ⟨by simp [transport, total], ?_, ?_⟩
    · rcases hu with hl | hh
      · exact Or.inr fun i => by simp [transport]; linarith [hl (e i)]
      · exact Or.inl fun i => by simp [transport]; linarith [hh (e i)]
    · intro i
      simp only [transport, ite_true, mul_neg]
      linarith [h (e i)]

end PackingFive
