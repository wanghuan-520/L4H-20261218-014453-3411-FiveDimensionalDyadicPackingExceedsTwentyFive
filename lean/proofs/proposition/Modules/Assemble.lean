import RadiusPacked

namespace PackingFive

def ExactPacking : Prop := (
∃ (B : ℤ) (P : Finset (Fin 5 → ℤ)),
  0 ≤ B ∧
  0 ∈ P ∧
  25 < P.card ∧
  (∀ x ∈ P, Finset.sum Finset.univ x = 0 ∧
    ∀ i : Fin 5, -B ≤ x i ∧ x i ≤ B) ∧
  (∀ x ∈ P, ∀ y ∈ P,
    ∃ (j : ℕ) (z : Fin 5 → ℤ),
      j ≤ 2 ∧
      Finset.sum Finset.univ z = 0 ∧
      ((∀ i : Fin 5, -1 ≤ z i) ∨ (∀ i : Fin 5, z i ≤ 1)) ∧
      (∀ i : Fin 5, x i - y i = (2 : ℤ) ^ j * z i))
)


set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem disproofFrom
    (covers_raw : ∀ p ∈ raw, p = (0, 0, 0, 0, 0) ∨ p ∈ domain.map vertex)
    (certificate : Tree) (verified : verify edge domain 24 certificate = true) : ¬ ExactPacking := by
  classical
  rintro ⟨B, P, _, zeroP, threshold, _, pair⟩
  let Q := (P.erase 0).image vec
  let C := domain.toFinset.filter fun i => vertex i ∈ Q
  have hcovered : C.image vertex = Q := by
    ext p
    simp only [C, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Q, Finset.mem_erase]
    constructor
    · rintro ⟨i, ⟨_, ⟨x, hx, he⟩⟩, hi⟩
      exact ⟨x, hx, he.trans hi⟩
    · rintro ⟨x, ⟨hne, hP⟩, rfl⟩
      obtain ⟨j, z, hj, hzsum, hz, hxy⟩ := pair x hP 0 zeroP
      rcases covers_raw (vec x) (packing_raw x j z hj hzsum hz hxy) with hz | hv
      · exact False.elim (hne (vec_injective hz))
      · obtain ⟨i, hdom, hv⟩ := List.mem_map.mp hv
        exact ⟨i, ⟨hdom, ⟨x, ⟨hne, hP⟩, hv.symm⟩⟩, hv⟩
  have hc : Clique edge C := by
    intro i hi k hk _
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨y, hy, hf⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).2
    obtain ⟨j, z, hj, _, hz, hxy⟩ := pair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    unfold edge
    rw [← he, ← hf]
    exact compatible_of_pair x y j z hj hz hxy
  have ub := verify_sound edge certificate domain 24 verified C hc
    (fun i hi => List.mem_toFinset.mp (Finset.mem_filter.mp hi).1)
  have bound : Q.card ≤ 24 := by
    rw [← hcovered]
    exact Finset.card_image_le.trans ub
  have eq : Q.card = (P.erase 0).card := Finset.card_image_of_injective _ vec_injective
  have orig := Finset.card_erase_add_one zeroP
  omega

end PackingFive
