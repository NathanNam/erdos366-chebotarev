import W68Value
import W68Sum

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
include hφ
open scoped TensorProduct

theorem tensor_eval (a : (prism v.resPrime).R E) :
    GermRing.mk _ (fun i => listenAt Z hm φ i ((action Z E L m).rep a i)) =
      evalOut Z G L a := by
  induction a using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨r,hr⟩ := GermRing.surj Z.U.toFilter (Erdos366.Action.ordinary Z L m x)
    have hd : ∀ᶠ i in Z.U, (action Z E L m).rep (x ⊗ₜ[ℤ] t) i = Over.l (r i) * Over.r t := by
      apply GermRing.eq.mp
      unfold action
      rw [represents]
      change Erdos366.Action.extend (Erdos366.Action.ordinary Z L m) E (wrap E _ (x ⊗ₜ[ℤ] t)) = _
      rw [wrap_tmul,map_mul,extend_left,extend_right,
        ← hr,GermRing.map_mk,← map_mul]
      rfl
    have hor : evalOut Z G L (Algebra.TensorProduct.includeRight (R := ℤ) t) =
        GermRing.mk _ (fun i => φ i (modO (p^L) t)) := by
      rw [eval_apply,GermRing.eq]
      have e : slotEv (prism v.resPrime) 0 G (Algebra.TensorProduct.includeRight (R := ℤ) t) =
          G t := by
        change slotEv (prism v.resPrime) 0 G ((1 : (prism v.resPrime).A) ⊗ₜ[ℤ] t) = G t
        rw [slotEv_tmul,map_one,map_one,one_mul]
      rw [e]
      exact (label_event hφ t).mono (fun _ h => h.symm)
    have he : x ⊗ₜ[ℤ] t = algebraMap _ ((prism v.resPrime).R E) x *
        Algebra.TensorProduct.includeRight (R := ℤ) t := by
      apply (wrap E _).injective
      rw [wrap_tmul,map_mul,wrap_left,wrap_right]
    conv_rhs => rw [he,map_mul,hor,← on_digits Z G hm,← hr,GermRing.map_mk,← map_mul]
    apply GermRing.eq.mpr
    filter_upwards [hd,hφ.2] with i hi hi'
    obtain ⟨ψ,hψ⟩ := hi'
    rw [hi,listen_good Z hm φ i hψ,map_mul,Over.lift_l,Over.lift_r,Pi.mul_apply,hψ]
    rfl
  | add x y hx hy =>
    rw [map_add,← hx,← hy,← map_add,GermRing.eq]
    filter_upwards [(action Z E L m).add x y,hφ.2] with i hi hi'
    obtain ⟨ψ,hψ⟩ := hi'
    rw [hi,Pi.add_apply,listen_good Z hm φ i hψ,listen_good Z hm φ i hψ,
      listen_good Z hm φ i hψ,map_add]

end
end Erdos366.First
