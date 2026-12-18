import Packed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace PackingFive

def raw : List V := do
  let a ← List.range 6
  let b ← List.range 6
  let c ← List.range 6
  let d ← List.range 6
  if a+b+c+d ≤ 5 then
    let k ← [1, 2, 4, -1, -2, -4]
    pure (k * ((a : ℤ) - 1), k * ((b : ℤ) - 1), k * ((c : ℤ) - 1),
      k * ((d : ℤ) - 1), k * ((5 : ℤ) - a - b - c - d - 1))
  else []

theorem raw_contains (z : Fin 5 → ℤ) (sumZ : ∑ i, z i = 0)
    (lower : ∀ i, -1 ≤ z i) (k : ℤ) (hk : k ∈ ([1, 2, 4, -1, -2, -4] : List ℤ)) :
    vec (fun i => k * z i) ∈ raw := by
  let a := (z 0 + 1).toNat
  let b := (z 1 + 1).toNat
  let c := (z 2 + 1).toNat
  let d := (z 3 + 1).toNat
  have ha : (a : ℤ) = z 0 + 1 := Int.toNat_of_nonneg (by linarith [lower 0])
  have hb : (b : ℤ) = z 1 + 1 := Int.toNat_of_nonneg (by linarith [lower 1])
  have hc : (c : ℤ) = z 2 + 1 := Int.toNat_of_nonneg (by linarith [lower 2])
  have hd : (d : ℤ) = z 3 + 1 := Int.toNat_of_nonneg (by linarith [lower 3])
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at sumZ
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) = 0 at sumZ
  have hs : a + b + c + d ≤ 5 := by have h := lower 4; omega
  simp only [raw, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range]
  refine ⟨a, by omega, b, by omega, c, by omega, d, by omega, ?_⟩
  simp only [hs, ite_true, List.mem_flatMap]
  refine ⟨k, hk, ?_⟩
  change vec (fun i => k * z i) ∈ [_]
  apply List.mem_singleton.mpr
  unfold vec
  rw [ha, hb, hc, hd]
  have he : (5 : ℤ) - (z 0 + 1) - (z 1 + 1) - (z 2 + 1) - (z 3 + 1) - 1 = z 4 := by omega
  simp [he]

theorem packing_raw (x : Fin 5 → ℤ) (j : ℕ) (z : Fin 5 → ℤ)
    (hj : j ≤ 2) (hzsum : ∑ i, z i = 0)
    (hz : (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1))
    (hxy : ∀ i, x i - 0 = (2 : ℤ) ^ j * z i) : vec x ∈ raw := by
  have hx : x = fun i => (2 : ℤ) ^ j * z i := by
    funext i
    simpa using hxy i
  rcases hz with lower | upper
  · rw [hx]
    apply raw_contains z hzsum lower
    interval_cases j <;> decide
  · let z' : Fin 5 → ℤ := fun i => -z i
    have sum' : ∑ i, z' i = 0 := by simp [z', hzsum]
    have lower' (i : Fin 5) : -1 ≤ z' i := by dsimp [z']; linarith [upper i]
    have hneg : x = fun i => (-((2 : ℤ) ^ j)) * z' i := by
      rw [hx]
      funext i
      simp [z']
    rw [hneg]
    apply raw_contains z' sum' lower'
    interval_cases j <;> decide

end PackingFive
