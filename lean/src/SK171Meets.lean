import SK171Letter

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.GainLink.Packet

/-- Simultaneous overlap on the prior reading. One common modulus,
precision and root work for every letter of the chosen model. -/
theorem priorMeets (pr : Finset Nat.Primes) (hp : p ∈ pr) :
    ∀ᶠ g : ℕ in atTop, ∀ (a : Plan d g), markerClause d a → ∀ l : ℕ, l ≤ g^40 →
    ∀ W : ScaledModel v.val a.κ₀,
      ∃ (m : ℕ) (_ : NeZero m) (h : modulus pr l ∣ m) (D : JetRange (G := g) d p v m),
        (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (g:ℝ)^60 ≤
          Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
        ∀ i : ↥d.positiveMass, Asymptotic.const W.U
          (a.out.mass * (R (counts d.marked i.val) * ((l:ℝ) * Real.log p.val))) ≤
          prefixOverlap d p v a W m D pr l h (.inl (.inl i)) := by
  filter_upwards [Filter.eventually_all.mpr (letterCredit d p v pr hp),
    eventually_gt_atTop 0] with g hf hg
  intro a hc l hl W
  choose c cut h using fun i => hf i a W l hl
  let top := fun t => Finset.univ.sup (fun i => cut i t)
  obtain ⟨m,hm,hd,D,_,hp',hr,_,ht,_⟩ :=
    prefixLate d p v a l pr (Finset.univ.sup c) top hc hg
  refine ⟨m,hm,hd,D,ht,fun i => h i m hd D ?_ ?_ ht⟩
  · exact (Finset.le_sup (f := c) (Finset.mem_univ i)).trans hp'
  · exact (Finset.le_sup (f := fun j => cut j D.prec) (Finset.mem_univ i)).trans hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priorMeets
