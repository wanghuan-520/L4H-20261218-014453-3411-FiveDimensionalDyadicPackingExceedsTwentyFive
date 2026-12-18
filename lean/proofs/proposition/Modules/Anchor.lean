import Rank

namespace PackingFive

abbrev Point := Fin 5 → ℤ

def Admissible (x y : Point) : Prop :=
  ∃ (j : Nat) (z : Point), j ≤ 2 ∧ (∑ i, z i) = 0 ∧
    ((∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1)) ∧
    ∀ i, x i - y i = (2 : ℤ) ^ j * z i

theorem choose_anchor (P : Finset Point) (hcard : 1 < P.card) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ x ∈ P, ∀ y ∈ P,
      rankFun (x - y) ≤ rankFun (a - b) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  let candidates := (P ×ˢ P).filter fun p => p.1 ≠ p.2
  have nonempty : candidates.Nonempty := ⟨(x,y), by simp [candidates, hx, hy, hxy]⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := candidates.exists_max_image
    (fun p => rankFun (p.1 - p.2)) nonempty
  have ha : a ∈ P ∧ b ∈ P ∧ a ≠ b := by
    simpa [candidates, and_assoc] using hab
  refine ⟨a, ha.1, b, ha.2.1, ha.2.2, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, rankFun, Pi.zero_apply, Int.natAbs_zero, pow_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    calc
      _ = ∑ _ : Fin 5, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (by decide)
  · exact hmax (x,y) (by simp [candidates, hx, hy, hxy])

def normalized (a : Point) (e : Fin 5 ≃ Fin 5) (s : Bool) (x : Point) :=
  transport e s (x - a)

theorem normalize_pair (a : Point) (e : Fin 5 ≃ Fin 5) (s : Bool) {x y : Point}
    (h : Admissible x y) : Admissible (normalized a e s x) (normalized a e s y) := by
  obtain ⟨j,z,jbound,hs,hz,hpair⟩ := h
  have before : ∀ i, (x - a) i - (y - a) i = (2 : ℤ) ^ j * z i := by
    intro i
    simp only [Pi.sub_apply]
    linarith [hpair i]
  obtain ⟨hs', hz', he⟩ := pair_transport e s j before hs hz
  exact ⟨j, transport e s z, jbound, hs', hz', he⟩

theorem normalized_rank (a : Point) (e : Fin 5 ≃ Fin 5) (s : Bool) (x y : Point) :
    rankFun (normalized a e s x - normalized a e s y) = rankFun (x - y) := by
  unfold normalized
  rw [← transport_sub, rank_transport]
  congr 1
  funext i
  simp only [Pi.sub_apply]
  omega

end PackingFive
