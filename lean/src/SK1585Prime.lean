import SK1552End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.BatchGate Real Erdos366.UniformStep Erdos366.Phases
open Global366.GainLink.Packet Module

theorem prime1585 :
    ∃ v : FinPlace E, v.resPrime.val = r.p ∧ Split E v.resPrime.val ∧
      (G:ℝ)^6 ≤ log v.resPrime.val ∧ log v.resPrime.val ≤ (G:ℝ)^6 + 1 + grain G ∧
      Injects G (log v.resPrime.val) r.t ∧ ∀ l, ¬ v.resPrime.val ∣ modulus pr l := by
  obtain ⟨hr,hp,hq,_,sp,⟨v⟩,lo,hi⟩ := r.joint
  refine ⟨v.val,v.property,?_⟩
  rw [v.property]
  have ht := r.pl.2.1.2.2.1
  rw [hr] at ht
  refine ⟨sp,lo,hi,ht,?_⟩
  intro l h
  have hx : r.p ∣ ∏ p ∈ pr, p.val := hp.dvd_of_dvd_pow h
  obtain ⟨q,mem,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hx
  exact hq ⟨q,mem,((Nat.prime_dvd_prime_iff_eq hp q.property).mp hd).symm⟩

theorem grid1585 :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    ∀ x y, q.p.mix x y = ∏ i, grid1498Wide d t i (q.word x i) (q.word y i) := by
  intro q x y
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prime1585
#print axioms Erdos366.Skeleton.Neutral.grid1585
