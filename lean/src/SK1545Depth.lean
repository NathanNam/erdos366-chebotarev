import SK1543End
import SK1544End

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


open scoped BigOperators
open Global366.GainLink.Packet
open Erdos366.Skeleton.Depths
open Real

theorem radius1545 {cap : ℝ} (hp : 0 < cap) :
    ∀ᶠ G : ℕ in atTop, 0 < G ∧ 0 ≤ radius203 G cap ∧ radius203 G cap ≤ (G:ℝ)^6 ∧
      (G:ℝ)^6 + (G:ℝ)*cap ≤ (G:ℝ)^250 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (150:ℝ)), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop cap)] with G hg hc
  have h₀ : (150:ℝ) ≤ (G:ℝ) := hg
  have h₁ : 1 ≤ (G:ℝ) := by linarith
  have hlog := log_nonneg h₁
  have hlog' : log (G:ℝ) ≤ (G:ℝ) := (log_le_sub_one_of_pos (by linarith : 0 < (G:ℝ))).trans
    (sub_le_self _ zero_le_one)
  have hs : Real.sqrt G ≤ (G:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  refine ⟨by exact_mod_cast (show 0 < (G:ℝ) by linarith), by unfold radius203; positivity,
    ?_,cutoff1520 (by linarith) hc⟩
  calc
    _ ≤ (G:ℝ)*G*G*G := by unfold radius203; gcongr
    _ = (G:ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

omit [IsGalois ℚ E] in
theorem depth1545 (p₀ : ℕ → ℕ) {cap : ℝ} (hp : 0 < cap) :
    ∀ᶠ G : ℕ in atTop, ∀ {W₀ : ℝ} (t : List (Move1493Wide d G cap))
      (a : Array1497Wide d p₀ t W₀) (i : Move1493Wide d G cap),
      let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
      let b := (𝔼 z, u z) - radius203 G cap
      b ∈ Set.Icc 0 ((G:ℝ)^250) ∧ ∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250) := by
  filter_upwards [radius1545 hp] with G h W₀ t a i
  intro u b
  obtain ⟨hg,h₀,h₁,h₂⟩ := h
  let : Nonempty (Fin a.p.A) := ⟨⟨0,a.p.many⟩⟩
  let : Nonempty (Fin (Count d)) := ⟨firstIdx187 d⟩
  have hbounds (z : Fin a.p.A × Fin (Count d)) :
      u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250) := by
    have hs (j : Fin (G-1)) := levelsRange1497Wide d t hp j (a.word z.1 j)
    have hh := i.range z.2
    dsimp only [u]
    rw [a.top,add_assoc]
    refine ⟨le_add_of_nonneg_right (add_nonneg
      (Finset.sum_nonneg fun j _ => (hs j).1) hh.1),?_⟩
    refine (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun j _ => (hs j).2) hh.2)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ G from hg),Nat.cast_one,sub_mul,one_mul,sub_add_cancel]
    exact h₂
  exact ⟨⟨sub_nonneg.mpr (h₁.trans (Finset.le_expect Finset.univ_nonempty
    fun z _ => (hbounds z).1)), (sub_le_self _ h₀).trans
    (Finset.expect_le Finset.univ_nonempty fun z _ => (hbounds z).2)⟩,hbounds⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radius1545
#print axioms Erdos366.Skeleton.Neutral.depth1545
