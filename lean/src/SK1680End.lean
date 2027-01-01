import SK1672Codes

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Real Erdos366.BatchGate
omit [IsGalois ℚ E]
variable {N : ℕ}
set_option maxHeartbeats 1250000

def aux1680 (q : Fin (G^2) → Fin N → ℕ) : Finset ℕ :=
  univ.image (fun i : Fin (G^2) × Fin N => q i.1 i.2)

theorem point1680 {q : Fin (G^2) → Fin N → ℕ}
    (hq : ∀ j, admissiblePrimes E G (q j)) (hg : 5 ≤ G) :
    ∀ k ∈ aux1680 q, k.Prime ∧ G ≤ k ∧ log k ≤ 2*(G:ℝ)^3 ∧ log k < (G:ℝ)^6/2 := by
  have hg' : 5 ≤ (G:ℝ) := by exact_mod_cast hg
  have h₃ : (G:ℝ) ≤ (G:ℝ)^3 := le_self_pow₀ (by linarith) (by decide)
  have h₄ : 4 < (G:ℝ)^3 := by linarith only [hg',h₃]
  intro k hk
  obtain ⟨⟨i,l⟩,_,rfl⟩ := mem_image.mp hk
  change (q i l).Prime ∧ G ≤ q i l ∧ log (q i l) ≤ 2*(G:ℝ)^3 ∧ log (q i l) < (G:ℝ)^6/2
  obtain ⟨hp,_,lo,hi⟩ := (hq i).2 l
  have hlog : log (q i l) ≤ 2*(G:ℝ)^3 := by
    have h := Real.log_le_log (by exact_mod_cast hp.pos) hi
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
    linarith only [h,h₄,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hp,?_,hlog,hlog.trans_lt ?_⟩
  · have h : (G:ℝ) ≤ q i l := by
      linarith only [h₃,lo,Real.add_one_le_exp ((G:ℝ)^3)]
    exact_mod_cast h
  · linarith only [mul_lt_mul_of_pos_right h₄ (show 0 < (G:ℝ)^3 by linarith only [h₄])]

theorem budget1680 {q : Fin (G^2) → Fin N → ℕ}
    (hq : ∀ j, admissiblePrimes E G (q j)) (hg : 5 ≤ G) :
    0 < (∏ k ∈ aux1680 q, (k:ℝ)) ∧
    log (∏ k ∈ aux1680 q, (k:ℝ)) ≤ 2*(N:ℝ)*(G:ℝ)^5 := by
  have h := point1680 hq hg
  have hp (k : ℕ) (hk : k ∈ aux1680 q) : 0 < (k:ℝ) := by
    exact_mod_cast (h k hk).1.pos
  have hc : (aux1680 q).card ≤ G^2*N := by
    refine card_image_le.trans ?_
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,le_refl]
  have hc' : ((aux1680 q).card : ℝ) ≤ (G:ℝ)^2*N := by exact_mod_cast hc
  refine ⟨prod_pos hp,?_⟩
  rw [Real.log_prod (fun k hk => (hp k hk).ne')]
  calc
    _ ≤ ∑ _k ∈ aux1680 q, 2*(G:ℝ)^3 := sum_le_sum fun k hk => (h k hk).2.2.1
    _ = ((aux1680 q).card : ℝ) * (2*(G:ℝ)^3) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (G:ℝ)^2*N * (2*(G:ℝ)^3) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

theorem auxiliary1680 (K : Type) [Field K] [NumberField K] (pr : Finset Nat.Primes) (N : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ q : Fin (G^2) → Fin N → ℕ, (∀ j, admissiblePrimes K G (q j)) →
      ∀ p : ℕ, (G:ℝ)^6/2 ≤ log p →
      (∀ k ∈ aux1680 q, k ≠ 0 ∧ k ≠ p) ∧
      (∀ l : ℕ, ∀ x : residueSlots1672 K (aux1680 q),
        residueMap x.2.val (modulus pr l : 𝓞 K) ≠ 0) ∧
      0 < (∏ k ∈ aux1680 q, (k:ℝ)) ∧
      log (∏ k ∈ aux1680 q, (k:ℝ)) ≤ (G:ℝ)^6 := by
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop (2*N),
    eventually_gt_atTop (∏ r ∈ pr, r.val)] with G hg hn hpr q hq p hstar
  have hd := point1680 hq hg
  have hb := budget1680 hq hg
  refine ⟨fun k hk => ⟨(hd k hk).1.ne_zero,?_⟩,?_,hb.1,hb.2.trans ?_⟩
  · intro he
    exact (hd k hk).2.2.2.not_ge (he.symm ▸ hstar)
  · intro l x
    rw [map_natCast,Ne,zeroChar186,x.2.property]
    intro he
    have h := hd x.1.val x.1.property
    have hx : x.1.val ∣ ∏ r ∈ pr, r.val := h.1.dvd_of_dvd_pow he
    have hpos : 0 < ∏ r ∈ pr, r.val := prod_pos fun r _ => r.property.pos
    exact hpr.not_ge (h.2.1.trans (Nat.le_of_dvd hpos hx))
  · have hn' : 2*(N:ℝ) ≤ G := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right hn' (show 0 ≤ (G:ℝ)^5 by positivity)).trans_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.aux1680
#print axioms Erdos366.Skeleton.Neutral.point1680
#print axioms Erdos366.Skeleton.Neutral.budget1680
#print axioms Erdos366.Skeleton.Neutral.auxiliary1680
