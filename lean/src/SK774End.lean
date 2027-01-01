import SK773End
import SK772End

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


open Finset
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
variable {D : Type} [LinearOrder D] [Fintype D]

theorem balanced774 (x : D → ℝ) (hx : Monotone x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : D → ℝ, (∀ i, 0 < d i ∧ d i ≤ δ) ∧ ∀ i, d i * balance771 x d i = δ := by
  cases isEmpty_or_nonempty D with
  | inl h => exact ⟨fun _ => δ,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr h =>
    let H := 1 + 2 * (Fintype.card D : ℝ)
    have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
    have hH₀ : 0 < H := zero_lt_one.trans_le hH
    let S := Set.Icc (fun _ : D => δ/H) (fun _ => δ)
    have hm : S.Nonempty := ⟨fun _ => δ,fun _ => div_le_self hδ.le hH,le_rfl⟩
    have hp (d : D → ℝ) (hd : d ∈ S) (i : D) : 0 < d i :=
      (div_pos hδ hH₀).trans_le (hd.1 i)
    have hb (d : D → ℝ) (hd : d ∈ S) (i : D) : 0 < balance771 x d i :=
      zero_lt_one.trans_le (full773 x hx d (hp d hd) i).1
    let F := fun (d : D → ℝ) i => δ / balance771 x d i
    have hF : Set.MapsTo F S S := by
      intro d hd
      exact ⟨fun i => div_le_div_of_nonneg_left hδ.le (hb d hd i) (full773 x hx d (hp d hd) i).2,
        fun i => div_le_self hδ.le (full773 x hx d (hp d hd) i).1⟩
    have hc (i : D) : ContinuousOn (fun d => F d i) S :=
      continuousOn_const.div (continuousBalance773 x hx S hp i) fun d hd => (hb d hd i).ne'
    have ht : ∀ d ∈ S, ∀ e ∈ S, ∀ r : ℝ, 1 < r →
        (∀ i, d i ≤ r * e i) → (∀ i, e i ≤ r * d i) → ∀ i, F d i < r * F e i := by
      intro d hd e he r hr hde hed i
      unfold F
      rw [← mul_div_assoc,div_lt_div_iff₀ (hb d hd i) (hb e he i)]
      linarith only [mul_lt_mul_of_pos_left
        (contract771 x d e hr hx (hp d hd) (hp e he) hde hed i) hδ]
    obtain ⟨d,hd,he⟩ := fixed772 S isCompact_Icc hm hp F hF hc ht
    refine ⟨d,fun i => ⟨hp d hd i,hd.2 i⟩,fun i => ?_⟩
    exact (eq_div_iff (hb d hd i).ne').mp (congrFun he.symm i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.balanced774
