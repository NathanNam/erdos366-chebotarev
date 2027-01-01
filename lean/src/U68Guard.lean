import H68Profiles
import U68Entry
import S14Source

namespace Erdos366.Product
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

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
local notation "G" => branchOf (v := v) ι σ
variable {T : ℝ}

theorem tap_floor (j L m : ℕ) (f : ℝ → ℝ) :
    Probe.tap 0 ≤ arithmetic Z I ι σ 0 j L m f := by
  rw [arithmetic,literalJet,up_zero]
  exact Probe.tap_le_pull _ _ _

/-- A smaller order with an almost everywhere bounded height. -/
theorem guard_jet (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L)
    (hm : L < m) (hj : j ≤ J) {k : ℕ} (hk : k ≤ j) (hb : IsBand b)
    (ht : 0 ≤ T) (he : ∀ᵐ z ∂logHaar, z ∈ b → z*T ≤ top v.resPrime n L m)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hd : ∀ᵐ z ∂logHaar, z ∈ b → f z ≤ T) :
    Admissible b (top v.resPrime n L m) f ∧
    arithmetic Z I ι σ 0 k L m f ≤ arithmetic Z I ι σ 0 j L m (rise 0 T b) := by
  have h : Admissible b (top v.resPrime n L m) f := by
    refine ⟨hf,hs,?_⟩
    obtain ⟨l,hl',hh⟩ := hb.lower
    filter_upwards [he,hd] with z hz hu hzb
    exact (mul_le_mul_of_nonneg_left (hu hzb) (hl'.le.trans (hh hzb))).trans (hz hzb)
  have hr := rect_ok ht hb he
  have hs' : f ⊔ rise 0 T b =ᵐ[logHaar] rise 0 T b := by
    filter_upwards [hd,hs] with z hd' hs''
    change f z ⊔ rise 0 T b z = _
    apply sup_eq_right.mpr
    by_cases hz : z ∈ b
    · rw [rise_of_mem _ _ hz,max_eq_right ht]
      exact hd' hz
    · rw [rise_of_notMem _ _ hz,hs'' hz]

  have hj' := (profile_laws Z I ι σ 0 hκ hJ hn (hk.trans hj) hl hm hb hf hs h.2.2).2.2
    _ hr.1 hr.2.1 hr.2.2
  have ha : arithmetic Z I ι σ 0 k L m (f ⊔ rise 0 T b) =
      arithmetic Z I ι σ 0 k L m (rise 0 T b) := by
    rw [arithmetic,arithmetic,base_shift,base_shift,
      base_ae (f := f ⊔ rise 0 T b) Z I _ _ _ hκ (hf.sup hr.1) hr.1 hs']
  rw [ha] at hj'
  refine ⟨h,(sup_eq_right.mp hj'.symm).trans ?_⟩
  exact ((Raise.profiles Z I ι σ 0 (PPlace.ofHom v.resPrime G) hκ hJ hn (hk.trans hj)
    hl hm hb hr).2.1 j hk hj)

end
end Erdos366.Product
