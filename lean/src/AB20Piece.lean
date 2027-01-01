import AB20Local
import AB20Precision

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

open Erdos366.Scale

/-- The depth allowance absorbs the clipped loss on the active set.
Outside that set the shallower reading has height zero. -/
theorem trimmed {s : Set ℝ} (hs : IsBand s) {r V c : ℝ} (hr : r ≤ c)
    (hh : ∀ t ∈ s, V + c/t ≤ H) :
    Cells.depth s V ≤ trim r (Cells.depth s H) := by
  intro t
  by_cases ht : t ∈ s
  · rw [trim,Cells.depth,Cells.depth,indicator_of_mem ht,indicator_of_mem ht]
    exact le_max_of_le_right (le_sub_iff_add_le.mpr
      ((add_le_add_right (div_le_div_of_nonneg_right hr (hs.pos ht).le) V).trans (hh t ht)))
  · rw [Cells.depth,indicator_of_notMem ht]
    exact le_max_left _ _

theorem piece_order (hκ : 0 < κ) (hP : 0 < P) (i : β)
    {V : ℝ} (hV : 0 < V) (hH : V ≤ H)
    (hh : ∀ t ∈ A.active i, V + (q i:ℝ) * valP v.resPrime P / t ≤ H)
    (hf : FitsAt A q H L d) :
    arithmetic Z I e (g i) b (q i) L d (Cells.depth (A.active i) V) ≤
      (arithmetic Z I e (g i) b (q i) L d (Cells.depth (A.active i) H)).pull
         (up b) (times (fun _ => ModO E (p^L)) P) := by
  obtain ⟨hd,J,n,hJ,hn,hL,hj,ht⟩ := hf
  have low := ht i V hV.le hH
  have high := ht i H (hV.le.trans hH) le_rfl
  by_cases hz : q i = 0
  · rw [(profile_laws Z I e (g i) b hκ hJ hn (hj i) hL hd (A.band i)
      low.1 low.2.1 low.2.2).1.2.2 hz]
    exact Probe.tap_le_pull _ _ _
  have h0 : ∀ u, 0 ≤ Cells.depth (A.active i) H u :=
    fun u => indicator_nonneg (fun _ _ => hV.le.trans hH) u
  obtain ⟨r,hr,hb,he⟩ := one_loss Z I e L d P b (g i) h0 hκ hJ hn (hj i)
    (Nat.one_le_iff_ne_zero.mpr hz) hL hd (A.band i) high hP
  exact (smaller Z I e L d b (g i) hκ hJ hn (hj i) hL hd (A.band i)
    (trim_admissible high hr) low (trimmed H (A.band i) hb hh)).trans he

end
end Erdos366.Scalar
