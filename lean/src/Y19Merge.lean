import Y19Family

namespace Erdos366.Bands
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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ}
    (I : Sector) {E : Type} [Field E] [NumberField E]
    {α : Type} {s : α → Set ℝ} (B : ∀ i, Frame Z (l+1) d (s i))
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

theorem merge (S : Finset α) (b : Plane) (G J : α → Probe Z.series I Y)
    (f : ∀ i, Y i →+ Y i)
    (hl : ∀ i, Probe.tap b ≤ G i)
    (hu : ∀ i, G i ⊔ (J i).pull b f ≤ (roof (B i) I E m).raw.shift b)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i)) :
    (stack b S G ⊔ (stack b S J).pull b f).cap b - (stack b S G).cap b =
      ∑ i ∈ S, ((G i ⊔ (J i).pull b f).cap b - (G i).cap b) := by
  have h₁ := bounded_add I B S b G hl (fun i => le_sup_left.trans (hu i)) hd hi
  have h₂ := bounded_add I B S b (fun i => G i ⊔ (J i).pull b f)
    (fun i => le_sup_of_le_left (hl i)) hu hd hi
  rw [stack_pair,← stack_pull] at h₂
  rw [h₁,h₂,Finset.sum_sub_distrib]

end
end Erdos366.Bands
