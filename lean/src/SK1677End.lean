import SK1677Recover

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


set_option maxHeartbeats 690000
set_option maxRecDepth 14000
open Erdos366.BatchGate Erdos366.RingGate Finset
open OAI.NumberTheory.Beal.Profile
open scoped NumberField
omit [IsGalois ℚ E]
variable {K : Type} [Field K] [NumberField K] {v₀ : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v₀ κ) {Ω : Type} [Finite Ω] [Nonempty Ω] {D : Env Ω}
    {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {v : FinPlace E}

theorem residue1677 {M : Matrix (Fin N) (Letters X Y) (𝓞 E)}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {H : ℝ} {h : Fin N → ℝ} {j : Fin N}
    {b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)} {w : Fin N → ℝ}
    {ord : (Tail X Y ⊕ Extra X) ≃ Fin (Fintype.card (Tail X Y ⊕ Extra X))}
    {f : (Tail X Y ⊕ Extra X) → ℝ} (hs : sweepList1663 v M R U H h j b w ord f)
    (G : ℕ) (x : (Tail X Y ⊕ Extra X) → Ω → 𝓞 E) (a : Tail X Y ⊕ Extra X)
    (base : ℝ) (V : Read Z.series (fun _ => D)) :
    let A := appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U
    let r := Matrix.of fun i z => ∑ k, b i k * residueMap v (A k z)
    let gain := fun i => (w i - h i)/2
    (f a = 0 → Read.tap (up base) (fun _ => x a) ≤ V) →
    (∀ z, ord z < ord a → Read.tap (up (base+H/(2*(G:ℝ)^2))) (fun _ => x z) ≤ V) →
    (∀ i, 0 < gain i → Read.tap (up (base + gain i / (G:ℝ)^2))
      (fun _ t => ∑ z, r i z * residueMap v (x z t)) ≤ V) →
    Read.tap (up (base + f a / (G:ℝ)^2)) (fun _ t => residueMap v (x a t)) ≤ V := by
  intro A r gain hm he hr
  obtain ⟨⟨last,c,hs',hf,_⟩,range,_⟩ := hs
  subst f
  exact supplyRead1677 Z (v:=v) (r:=r) (gain:=gain) (last:=last) (c:=c)
    hs' G x a base (H/(2*(G:ℝ)^2)) V (range G a).2 hm he hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1677
