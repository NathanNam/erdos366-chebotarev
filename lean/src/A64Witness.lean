import A64Transfer

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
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


open Erdos366.Jets
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

theorem shifted_multi (E : Type) [Field E] [NumberField E] (I : Sector)
    {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (a : Plane) :
    (multi Z E (block B I hx)).raw.shift a =
      (Probe.pi (fun _ : Over.Ix E => (block B I hx).raw.shift a)).pull a
        (fun _ => Over.equiv.toAddMonoidHom) := by
  change (overBlock Z E (block B I hx)).shift a = _
  rw [overBlock,← pull_shift_zero,shift_pi]

variable [IsGalois ℚ E]

theorem literal_witness (a : Plane) (I : Sector) (s : ℤ) (g : Fontaine.Branch v.resPrime E)
    (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (Ω : World Z.series) (z : Ω.Val (fun _ => ModO E (p^(l+1)))) :
    Ω.Has ((frameJet B a I s g j hx).pull a (overLit Z E (l+1))) z ↔
      Ω.Has (Probe.tap a : Probe Z.series I _) z ∧
      ∃ y : Ω.Val (fun i => Over E (T Z (l+1) i)),
        Ω.Has (Probe.tap a : Probe Z.series I _) y ∧
        Ω.Has ((multi Z E (block B I hx)).raw.shift a)
          (fun i ω => overLit Z E (l+1) i (z i ω) -
            (action Z E (l+1) m).rep ((slotXi (prism v.resPrime) s g)^j) i * y i ω) := by
  rw [World.has_pull,frameJet,World.has_transfer]
  rfl

def branchOf (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) : Fontaine.Branch v.resPrime E :=
  ι.comp σ.toRingEquiv.toRingHom

omit [IsGalois ℚ E] in
theorem distinct (ι : E →+* ℂ_[v.resPrime]) {σ τ : E ≃ₐ[ℚ] E}
    (hd : (σ,s) ≠ (τ,t)) :
    (s,branchOf (v := v) ι σ) ≠ (t,branchOf (v := v) ι τ) := by
  intro he
  obtain ⟨rfl,hb⟩ := Prod.mk.inj he
  apply hd
  have heq : σ = τ := by
    ext z
    exact ι.injective (DFunLike.congr_fun hb z)
  rw [heq]

end
end Erdos366.Action
