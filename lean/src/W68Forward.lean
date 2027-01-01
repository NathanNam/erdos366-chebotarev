import W68Evaluate

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable (Z) (G : Fontaine.Branch v.resPrime E)
variable {φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i}
variable {Z G} (hφ : Label Z G L φ) (hm : L ≤ m+1)
include hφ hm
open scoped TensorProduct

variable [IsGalois ℚ E]

theorem vanishes :
    ∀ᶠ i in Z.U, listenAt Z hm φ i ((action Z E L m).rep (monomial v.resPrime G 1) i) = 0 := by
  apply GermRing.eq_zero.mp
  rw [tensor_eval hφ,eval_apply,GermRing.eq_zero,monomial,pow_one,
    (slotEv_zero (prism v.resPrime) 0 G _).mpr (dvd_refl _)]
  exact Eventually.of_forall fun i => by rw [Z.sec_zero,map_zero]

theorem forward (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (hg : G = branchOf (v := v) ι σ) (hκ : 0 < κ) (hf : Window 0 f) :
    firstWin Z I L f φ ≤ arithmetic Z I ι σ 0 1 L m f := by
  rw [arithmetic,← hg,base_shift,up_zero,Probe.shift_zero,baseJet]
  refine Probe.le_iff.mpr fun Ω x hx => ?_
  obtain ⟨ht,hx⟩ := World.has_pull.mp hx
  obtain ⟨y,_,hy⟩ := World.has_transfer.mp hx
  refine World.has_pull.mpr ⟨ht,(tensor_supply Z hm φ hκ hf hy).congr ?_⟩
  filter_upwards [hφ.2,vanishes hφ hm] with i hi hz
  obtain ⟨ψ,hψ⟩ := hi
  rw [listen_good Z hm φ i hψ] at hz
  funext ω
  rw [listen_good Z hm φ i hψ,map_sub,Coeff.act_apply,map_mul,hz,zero_mul,sub_zero]
  obtain ⟨a,ha⟩ := modO_surjective (x i ω)
  rw [← ha,hψ]
  change Over.lift _ _ (Over.literal (t_cast Z L i) (modO _ a)) = _
  rw [Over.literal_modO,Over.lift_r]
  rfl

end
end Erdos366.First
