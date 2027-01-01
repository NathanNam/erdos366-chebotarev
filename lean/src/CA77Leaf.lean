import CA77Fork
import CA77Bands
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}

/-- At order zero only a floor is needed. At positive order the
assumption is the reading on the original marker, before restriction. -/
def Input (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (hd : 0 < d) (δ : ModO E (p^L)) (Ω : World Z.series) (I : Sector)
    (j n m : ℕ) (U : ℝ) (S : Set ℝ) (x : Ω.Val (fun _ => Extension d δ)) :=
  (j = 0 → ∀ k, Ω.Has (Probe.tap 0 : Probe Z.series I _) (readAt Ω hd δ k x)) ∧
  (0 < j → IsBand S ∧ Admissible S (top v.resPrime n L m) (rise 0 U S) ∧
    JetsAt Z ι σ hd δ Ω I j m (rise 0 U S) x)

theorem restrict_input {I : Sector} {j : ℕ} {S : Set ℝ} {a b U H : ℝ}
    {hd : 0 < d} {δ : ModO E (p^L)} {Ω : World Z.series}
    {x : Ω.Val (fun _ => Extension d δ)}
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (ha : 0 < a) (hH : 0 ≤ H) (hU : H ≤ U) (bnd : b*H ≤ top v.resPrime n L m)
    (sub : 0 < j → Icc a b ⊆ S)
    (hx : Input Z ι σ hd δ Ω I j n m U S x) :
    JetsAt Z ι σ hd δ Ω I j m (rise 0 H (Icc a b)) x := by
  have band := isBand_Icc ha b
  have sm := within_top band (show Icc a b ⊆ Iic b from fun _ h => h.2) hH bnd
  intro k
  by_cases hz : j = 0
  · have law := profile_laws Z I ι σ 0 hκ hJ hn hj hL hm band sm.1 sm.2.1 sm.2.2
    rw [law.1.2.2 hz,up_zero]
    exact hx.1 hz k
  have pos := Nat.pos_of_ne_zero hz
  obtain ⟨hs,big,hx'⟩ := hx.2 pos
  have law := profile_laws Z I ι σ 0 hκ hJ hn hj hL hm hs big.1 big.2.1 big.2.2
  have inc := sub pos
  have le : rise 0 H (Icc a b) ≤ rise 0 U S := by
    intro z
    by_cases e : z ∈ Icc a b
    · rw [rise_of_mem _ _ e,rise_of_mem _ _ (inc e)]
      exact max_le_max le_rfl hU
    · rw [rise_of_notMem _ _ e]
      by_cases f : z ∈ S
      · rw [rise_of_mem _ _ f]; exact le_max_left _ _
      · rw [rise_of_notMem _ _ f]
  have support : ∀ᵐ z ∂logHaar, z ∉ S → rise 0 H (Icc a b) z = 0 :=
    Eventually.of_forall fun _ e => rise_of_notMem _ _ (fun h => e (inc h))
  have cost : ∀ᵐ z ∂logHaar, z ∈ S → z * rise 0 H (Icc a b) z ≤ top v.resPrime n L m := by
    filter_upwards [logHaar_ae_pos,big.2.2] with z hp hc
    exact fun h => (mul_le_mul_of_nonneg_left (le z) hp.le).trans (hc h)
  have merge := law.2.2 _ sm.1 support cost
  rw [sup_eq_left.mpr le] at merge
  exact (hx' k).mono (le_sup_right.trans merge.ge)

end
end Erdos366.CoordinateGate
