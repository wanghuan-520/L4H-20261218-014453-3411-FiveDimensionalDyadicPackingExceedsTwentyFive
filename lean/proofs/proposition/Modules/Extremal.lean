import Anchor
import Normalizers

namespace PackingFive

theorem extremal_bound (P : Finset Point) (pair : ∀ x ∈ P, ∀ y ∈ P, Admissible x y) :
    P.card ≤ 25 := by
  classical
  by_contra! large
  obtain ⟨a, ha, b, hb, hab, maximal⟩ := choose_anchor P (by omega)
  obtain ⟨j, z, hj, hzsum, hz, h⟩ := pair a ha b hb
  have rawAB : vec (a - b) ∈ raw :=
    packing_raw (a - b) j z hj hzsum hz (by simpa using h)
  have nonzero : vec (a - b) ≠ (0, 0, 0, 0, 0) := by
    intro hzero
    exact hab (sub_eq_zero.mp (vec_injective (show vec (a - b) = vec 0 from hzero)))
  obtain ⟨i, hi, he⟩ := List.mem_map.mp ((coversRaw _ rawAB).resolve_left nonzero)
  obtain ⟨e,s,r,hr,hrep⟩ := normalize_index i hi
  let f := normalized b e s
  have hf : Function.Injective f := fun _ _ h =>
    sub_left_injective (transport_injective e s h)
  have fb : f b = 0 := by
    funext k
    simp [f, normalized, transport]
  let Q := P.image f
  have zeroQ : (0 : Point) ∈ Q := Finset.mem_image.mpr ⟨b,hb,fb⟩
  have faQ : f a ∈ Q := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have fa0 : f a ≠ 0 := by
    intro h
    apply hab
    apply hf
    exact h.trans fb.symm
  have faV : vec (f a) = vertex r := by
    rw [he, unvec_vec] at hrep
    exact hrep
  have qpair {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) : Admissible x y := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact normalize_pair b e s (pair u hu v hv)
  have bound {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) :
      rankFun (x - y) ≤ rankFun (f a) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    change rankFun (normalized b e s u - normalized b e s v) ≤ _
    rw [normalized_rank]
    simpa [f, normalized, rank_transport] using maximal u hu v hv
  let R := (Q.erase 0).erase (f a)
  let T := R.image vec
  let C := domain.toFinset.filter fun i => vertex i ∈ T
  have covers : C.image vertex = T := by
    ext p
    simp only [C, T, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨k, ⟨_, ⟨x,hx,hxk⟩⟩, hkp⟩
      exact ⟨x,hx,hxk.trans hkp⟩
    · rintro ⟨x,hx,rfl⟩
      have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
      obtain ⟨j,z,hj,hs,hz,hxy⟩ := qpair hx'.2 zeroQ
      have nonzeroX : vec x ≠ (0,0,0,0,0) :=
        fun hz => hx'.1 (vec_injective (show vec x = vec 0 from hz))
      obtain ⟨k,hk,hkx⟩ := List.mem_map.mp
        ((coversRaw _ (packing_raw x j z hj hs hz (by simpa using hxy))).resolve_left nonzeroX)
      exact ⟨k,⟨hk,⟨x,hx,hkx.symm⟩⟩,hkx⟩
  have clique : Clique edge C := by
    intro i hi k hk _
    obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨y,hy,hyk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).2
    obtain ⟨j,z,hj,_,hz,hxy⟩ := qpair
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
    unfold edge
    rw [← hxi, ← hyk]
    exact compatible_of_pair x y j z hj hz hxy
  have cp (i : Nat) (hi : i ∈ C) : i ∈ pool r := by
    obtain ⟨hd, ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp ht
    have hxQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hne : i ≠ r := by
      intro hir
      exact (Finset.mem_erase.mp hx).1 (vec_injective (by simpa [hir, ← faV] using hxv))
    obtain ⟨j,z,hj,_,hz,hxy⟩ := qpair faQ hxQ
    simp only [pool, List.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨List.mem_toFinset.mp hd, ⟨⟨⟨hne, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [← hxv, ← faV, rankVec_eq, rankVec_eq]
      simpa using bound hxQ zeroQ
    · rw [← hxv, ← faV, diff_vec, rankVec_eq, rankVec_eq]
      exact bound faQ hxQ
    · unfold edge
      rw [← faV, ← hxv]
      exact compatible_of_pair (f a) x j z hj hz hxy
  have cap := bound_pool r hr C clique cp
  have ct : T.card ≤ 23 := by rw [← covers]; exact Finset.card_image_le.trans cap
  have cq : T.card = R.card := Finset.card_image_of_injective _ vec_injective
  have er := Finset.card_erase_add_one zeroQ
  have er' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨fa0, faQ⟩)
  have eq : Q.card = P.card := Finset.card_image_of_injective _ hf
  change T.card = ((Q.erase 0).erase (f a)).card at cq
  omega

end PackingFive
