import AA19Shift
import Z19Recombined

namespace Erdos366.Cells
noncomputable section
open Erdos366.Aligned
set_option autoImplicit false
set_option maxHeartbeats 750000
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
variable (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : α → Fin m → Tilt v.resPrime) (x : α → Tilt v.resPrime)
    {s : α → Set ℝ} (B : ∀ i, Frame Z (l+1) d (s i)) (r : ∀ i, ι i → ℤ)
    [∀ i, Fintype (ι i)]
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

include B in
/-- One flag on the entire step profile and one reading per original label.
Each label collects precisely its shifted subpieces. No independence is used. -/
theorem recombined_increment_mod (hs : S.Nonempty)
    (hD : ∀ j z, z ∈ D j ↔ z.1 ∈ S ∧ μ z = j)
    (hN : ∀ j, (D j).Nonempty) (hU : ∀ j, j ∈ U) (hV : ∀ i z, z ∈ V i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i))
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i j, t i j ≠ 0)
    (he : ∀ i, nu v.resPrime (x i) ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ i j, nu v.resPrime (t i j) ≤ nu v.resPrime (x i))
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (hk : l+1 < k) (hk' : (n:ℝ) ≤ (p:ℝ)^(k-(l+1)))
    (hj : ∀ j, q j ≤ J) (hr : ∀ i z, (l:ℤ)+1 < (d:ℤ)+r i z)
    (hX : ∀ i z, (p:ℝ)^(r i z) * nu v.resPrime (x i) ≤ (n:ℝ)*Real.log p)
    (a : ℝ) :
    let G := flagRead Z I (l+1) d M (up a)
      (fun j => high S (fun i => Columns.level (s i) (nu v.resPrime (t i j))))
    let R := rowRead Z I (l+1) k e g q A a
      (fun j => high (D j) (fun z =>
        shifted v.resPrime (r z.1 z.2) (s z.1) (nu v.resPrime (x z.1)))) U
    (G ⊔ R.pull (up a) (times Y P)).cap (up a) - G.cap (up a) =
      BProbe.scale Z.U I (∑ i ∈ S,
        (nu v.resPrime (x i) * ∑ z, (q (μ ⟨i,z⟩) : ℝ) -
          finiteCost (slots v e (fun z => g (μ ⟨i,z⟩)) (r i)) (fun z => q (μ ⟨i,z⟩)) P
            (rowsOver v.resPrime (fun z => A (μ ⟨i,z⟩))) F (t i) (x i)) * width (s i)) := by
  intro G R
  let f := fun i j => Columns.level (s i) (nu v.resPrime (t i j))
  let T := fun z : Σ i, ι i =>
    shifted v.resPrime (r z.1 z.2) (s z.1) (nu v.resPrime (x z.1))
  have hg : G = stack (up a) S (fun i => flagRead Z I (l+1) d M (up a) (f i)) :=
    flag_join (Z := Z) (d := d) (l := l) I M (up a) f S hs (fun i j => fit (B i)
      (show nu v.resPrime (t i j) ∈ Icc 0 (ceiling v.resPrime (l+1) d) from
        ⟨height_nonneg _ _,(hle i j).trans (he i).2⟩))
  have hm := regroup_rows (Z := Z) (ι := ι) I e g q A S μ D U V a T hD hN hU hV
    (B hs.choose).pos hj hJ hn hl hk (fun j =>
      valid_family (α := Σ i, ι i) v.resPrime (fun z => s z.1) (fun z => r z.1 z.2)
        (fun z => nu v.resPrime (x z.1)) (D j) (fun z => (B z.1).band)
        (fun z => (he z.1).1) (fun z => hX z.1 z.2) hk')
  refine (congrArg₂ (fun g r : Probe Z.series I Y =>
    (g ⊔ r.pull (up a) (times Y P)).cap (up a) - g.cap (up a)) hg hm).trans ?_
  exact shifted_increment_mod (ι := ι) I B e (fun i z => g (μ ⟨i,z⟩)) r (fun i z => q (μ ⟨i,z⟩))
    P (fun i z => A (μ ⟨i,z⟩)) M F t x S hd hi hM hx ht he hle hJ hn hl hk hk'
      (fun i z => hj (μ ⟨i,z⟩)) hr hX a V hV

end
end Erdos366.Cells
