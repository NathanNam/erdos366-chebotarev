import Z19Group
import Z19Bands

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
    {Z : ScaledModel v κ} {l d m k n J : ℕ} (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α β : Type} {ι : α → Type} (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ) (A : β → Fin m → 𝓞 E)
    (S : Finset α) (μ : (Σ i, ι i) → β) (D : β → Finset (Σ i, ι i))
    (U : List β) (V : ∀ i, List (ι i))
local notation "p" => v.resPrime.val

theorem regroup_rows (a : ℝ) (f : (Σ i, ι i) → ℝ → ℝ)
    (hD : ∀ j z, z ∈ D j ↔ z.1 ∈ S ∧ μ z = j)
    (hN : ∀ j, (D j).Nonempty) (hU : ∀ j, j ∈ U) (hV : ∀ i z, z ∈ V i)
    (hκ : 0 < κ) (hj : ∀ j, q j ≤ J)
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (hk : l+1 < k)
    (hf : ∀ j, ∃ b, IsBand b ∧ ∀ z ∈ D j,
      Admissible b (Rho.top v.resPrime n (l+1) k) (f z)) :
    rowRead Z I (l+1) k e g q A a (fun j => high (D j) f) U =
      stack (up a) S (fun i => rowRead Z I (l+1) k e (fun z => g (μ ⟨i,z⟩))
        (fun z => q (μ ⟨i,z⟩)) (fun z => A (μ ⟨i,z⟩)) a (fun z => f ⟨i,z⟩) (V i)) := by
  let read := fun j F => (arithmetic Z I e (g j) a (q j) (l+1) k F).pull (up a)
    (fun _ => rowO E (p^(l+1)) (A j))
  let R := fun z => read (μ z) (f z)
  have he : (fun j => read j (high (D j) f)) = fun j => stack (up a) (D j) R := by
    funext j
    obtain ⟨b,hb,hf'⟩ := hf j
    refine (row_rejoin I Z e (g j) (q j) (A j) a f (D j) hκ hJ hn (hj j) hl hk hb
      (hN j) hf').trans (stack_congr _ _ fun z hz => ?_)
    change read j (f z) = read (μ z) (f z)
    rw [((hD j z).mp hz).2]
  let Y := fun _ : Z.ι => Fin m → ModO E (p^(l+1))
  exact (congrArg (fun T : β → Probe Z.series I Y =>
    U.foldr (fun j Q => Q ⊔ T j) (Probe.tap (up a))) he).trans
      (group_reads (up a) S U V D μ hD hU hV R)

end
end Erdos366.Aligned
