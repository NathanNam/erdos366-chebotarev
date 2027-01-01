import AD21Window

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

theorem prod_tap {ι : Type} {u : Ultrafilter ι} {S : Series u}
    {X γ : Type} [Finite X] [AddCommGroup X] [Fintype γ] (a : Plane) :
    Probe.pi (fun _ : γ => (Probe.tap a : Probe S I (fun _ => X))) = Probe.tap a := by
  refine le_antisymm (Probe.le_iff.mpr fun _ _ hx => World.has_pi.mpr fun j =>
    BProbe.tap_map hx (fun _ y => y j)) ?_
  exact Probe.le_iff.mpr fun _ _ hx => World.has_tap.mpr
    ⟨hx.typed, World.at_pi.mpr fun j => (World.has_tap.mp (World.has_pi.mp hx j)).2⟩

omit [IsGalois ℚ E] in
theorem tensor_full (l : ℕ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Columns.Fits Z (l+1) (zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t))) :
    (unshifted Z E (l+1) d I (Cells.depth (Cells.base v.resPrime) t)).pull 0
      (overLit Z E (l+1)) = Probe.tap (up t) := by
  change (overBlock Z E (master Z I hf)).pull 0 _ = _
  rw [Columns.coord,baseRead,literal_full Z I d t l hκ ht hf,prod_tap]
  exact Prefix.full_pull 0 (up t) (ModO.equiv (Over.basis E) (p^(l+1))).toAddMonoidHom
    (by simp [ht]) (ModO.equiv (Over.basis E) (p^(l+1))).injective

omit [IsGalois ℚ E] in
theorem tensor_shift (l : ℕ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Columns.Fits Z (l+1) (zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t))) :
    ((unshifted Z E (l+1) d I (Cells.depth (Cells.base v.resPrime) t)).shift (up b)).pull
      (up b) (overLit Z E (l+1)) = Probe.tap (up (b+t)) := by
  have eq := congrArg (fun P => Probe.shift P (up b)) (tensor_full (E := E) Z I d t l hκ ht hf)
  rw [Probe.shift_pull,zero_add,Probe.shift_tap,add_comm (up t) (up b),← up_add] at eq
  exact eq

end
end Erdos366.Depth
