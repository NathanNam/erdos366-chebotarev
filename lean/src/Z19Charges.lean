import Z19Contract
import Z19Error

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

variable {f g : ℝ → ℝ} {β : Type}
    (e : E →+* ℂ_[v.resPrime]) (σ : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (A : β → Fin m → 𝓞 E) (a : ℝ) (U : List β)

/-- The directed error from replacing f by g. The positive part is
taken pointwise before integration. -/
def charge (E : Type) [Field E] [NumberField E] (n : ℕ) (g f : ℝ → ℝ) : ℝ :=
  (Fintype.card (Over.Ix E):ℝ) * n *
    ((∫ u, (g ⊔ f) u ∂logHaar) - (∫ u, f u ∂logHaar))

omit [IsGalois ℚ E] in
theorem jet_charge (c : (prism v.resPrime).R E) (b : Plane) (hκ : 0 < κ)
    (hg : Fits Z n (zoomed v.resPrime κ k g))
    (hf : Fits Z n (zoomed v.resPrime κ k f)) :
    (literalJet Z I n k c b g).defect (literalJet Z I n k c b f) ≤
      BProbe.scale Z.U I (charge E n g f) := by
  have hu : Fits Z n (zoomed v.resPrime κ k (g ⊔ f)) := Cyclic.join_fit hg hf
  have hm := (jet_error I c hκ hg hu (fun _ _ => le_sup_left)).1
  have ht := (jet_error I c hκ hf hu (fun _ _ => le_sup_right)).2
  rw [base_shift,base_shift,Probe.defect_shift,base_read I c hg,base_read I c hf,
    ← BProbe.scale_defect,BProbe.scale_le]
  exact (BProbe.defect_mono hm le_rfl).trans ht

theorem tap_charge (E : Type) [Field E] [NumberField E] (b : Plane) (hκ : 0 < κ)
    (hg : Fits Z n (zoomed v.resPrime κ k g))
    (hf : Fits Z n (zoomed v.resPrime κ k f)) :
    ((unshifted Z E n k I g).shift b).defect ((unshifted Z E n k I f).shift b) ≤
      BProbe.scale Z.U I (charge E n g f) := by
  have hu : Fits Z n (zoomed v.resPrime κ k (g ⊔ f)) := Cyclic.join_fit hg hf
  have hm := master_increase (E := E) I hκ hg hu (fun _ _ => le_sup_left)
  have ht := master_increase (E := E) I hκ hf hu (fun _ _ => le_sup_right)
  rw [Probe.defect_shift]
  change (Cyclic.pack E I hg).raw.defect (Cyclic.pack E I hf).raw ≤ _
  rw [← BProbe.scale_defect,BProbe.scale_le]
  refine (BProbe.defect_mono hm le_rfl).trans ?_
  rw [BProbe.defect_of_ge ht,Cyclic.pack_cap E I hκ hu,Cyclic.pack_cap E I hκ hf,
    charge]
  exact le_of_eq (by ring)

end
end Erdos366.Aligned
