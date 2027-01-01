import SK1552Optimal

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


open Erdos366.MarkerFee
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.ShadowField Erdos366.FiniteShadow Erdos366.PacketFamily
open Erdos366.RawPacket Erdos366.ShadowHeight Erdos366.SourceCost
open Erdos366.RingGate Erdos366.ShadowGate Erdos366.SameGate
open Real Module

variable {X Y : Type} {A : Env X} {tag : L → Sector} {t : Tree L Unit}
  {δ : 𝓞 E} {I : Sector} {K : ℝ}

def sharp1552 (K : ℝ) (D : Erdos366.TwoCuts.Leaves E G tag A)
    (t : Tree L Unit) (out : Y → Extension (batch G) δ) : Prop :=
  ∀ (s : Finset ℕ) (p : ℕ), 0 < p → p ∉ s → log p ≤ 2*(log G)^3 →
  (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p s, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
  ∀ w : L → ℝ, (∀ l, 3*(log G)^3 + w l ∈ capSet1552 D l) →
  ∀ y i (σ : E →+* ℂ), ‖σ (coeff1501 δ i (out y))‖ ≤
    exp (Erdos366.ShadowHeight.total w t + lossFactor (nodes t) (finrank ℚ E) K s * (log G)^5)

omit [IsGalois ℚ E] in
theorem build1552 [Fintype X] [Nonempty X] (D : Erdos366.TwoCuts.Leaves E G tag A)
    (δ : 𝓞 E) (ck : Control E K) (hg : 4 ≤ log G)
    (ht : Ordered I t) (lab : labels tag t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (j : Y → X)
      (b : Erdos366.TwoCuts.Family Y) (out : Y → Extension (batch G) δ),
      Formed (fun _ : Unit => D) δ I t B j b (fun y _ => out y) ∧
      sharp1552 K D t out
    := by
  have hS : 1 ≤ Erdos366.ShadowGate.slack G := one_le_pow₀ (show 1 ≤ log G by linarith only [hg])
  have hH : 0 ≤ Erdos366.ShadowGate.cap t G := by
    unfold Erdos366.ShadowGate.cap Erdos366.ShadowGate.marker
    positivity
  let a := fun l => leafLoss G K + least1552 D l
  let f := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  have hx : ∀ _ : Unit, Inputs A (leaf_map D) a t := fun _ => tightInputs1552 D ck lab
  obtain ⟨Y,fy,ny,B,j,b,z,h⟩ := build_all E f hS hH ht hx Finset.univ
  refine ⟨Y,fy,ny,B,j,b,fun y => f (z () y),⟨fun _ => a,z,h,rfl⟩,?_⟩
  intro s p hp ho hlog bd w hw y i σ
  have hb := (h.2.2.2.1 () (Finset.mem_univ ())).2 y
  dsimp only [f]
  rw [coeffTable1501]
  apply (Erdos366.ShadowField.output ck (batch_positive G) s hp ho bd
    (a := a) (t := t) (v := z () y) hb i σ).trans
  apply exp_le_exp.mpr
  have bound := totalMono1552
    (a := least1552 D) (b := fun l => 3*(log G)^3 + w l)
    (fun l => (minimal1552 D l).2 (hw l)) t
  rw [Erdos366.FiniteShadow.shift] at bound
  unfold a
  rw [Erdos366.FiniteShadow.shift]
  have hp₀ := Erdos366.SameGate.polylog (e := finrank ℚ E) (nodes t) s ck.pos
    (show 1 ≤ log G by linarith only [hg]) hlog
  unfold gateLoss at hp₀
  linarith only [bound,hp₀]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sharp1552
#print axioms Erdos366.Skeleton.Neutral.build1552
