import SK170Bill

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
variable (b : Stage d) (sys : WindowPrice.System E) (l : ℕ)

/-- Strip the prefix from the actual bill even without any quantitative
information about its overlap. -/
theorem billWithoutPrefix (hc : markerClause d a) (hG : 0 < G) :
    let m := jetLoss d * (G:ℝ)^60
    let u := (G:ℝ)^60
    reducedCapacity d a id ∅ l m u -
      ((sys.W v.val a.κ₀).cost (beforePrefixes d a) -
        (sys.W v.val a.κ₀).cost ((XZ d a).background.scale (usedFraction G m u))) /
          normalizer (XZ d a) - usedFraction G m u * (G:ℝ)^110 ≤
      priorBill d b a sys p v l := by
  simpa only [add_zero] using billCredit d p v a l b sys 0 (by
    simpa only [mul_zero,sub_zero] using prefixBasePrice d p v a b.pr l sys hc hG)

/-- With the numerical meet estimate, the precise coefficient of the
prefix term survives normalization. The unpriced leaf terms remain. -/
theorem billWithPrefix (hc : markerClause d a) (hG : 0 < G)
    (h : ∀ W : ScaledModel v.val a.κ₀,
      ∃ (m : ℕ) (_ : NeZero m) (h : modulus b.pr l ∣ m) (D : JetRange (G := G) d p v m),
        (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
          Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
        ∀ i : ↥d.positiveMass, Asymptotic.const W.U
          (a.out.mass * (R (counts d.marked i.val) * ((l:ℝ) * Real.log p.val))) ≤
          prefixOverlap d p v a W m D b.pr l h (.inl (.inl i))) :
    let m := jetLoss d * (G:ℝ)^60
    let u := (G:ℝ)^60
    reducedCapacity d a id ∅ l m u -
      ((sys.W v.val a.κ₀).cost (beforePrefixes d a) -
        (sys.W v.val a.κ₀).cost ((XZ d a).background.scale (usedFraction G m u))) /
          normalizer (XZ d a) + rTotal d * ((l:ℝ) * Real.log p.val) -
            usedFraction G m u * (G:ℝ)^110 ≤ priorBill d b a sys p v l :=
  billCredit d p v a l b sys _ (prefixWithCredit d p v a b.pr l sys hc hG h)

/-- The root cutoff in the scalar formula can depend on the chosen
precision. Accommodate any such cutoff before evaluating the meets. -/
theorem prefixLate (pr : Finset Nat.Primes) (C : ℕ) (cut : ℕ → ℕ)
    (hc : markerClause d a) (hG : 0 < G) :
    ∃ (m : ℕ) (_ : NeZero m) (h : modulus pr l ∣ m) (D : JetRange (G := G) d p v m),
      C ≤ D.N ∧ C ≤ D.prec ∧ cut D.prec ≤ D.root ∧
      modulus pr l * v.val.resPrime.val ^ D.prec ∣ m ∧
      (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
      ∀ W : ScaledModel v.val a.κ₀,
      ((reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)).read W).UB
        ((beforePrefixes d a).read W)
        (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c : Alphabet d,
          (Asymptotic.const W.U (a.out.mass * (Module.finrank ℚ E : ℝ) *
            Real.log (modulus pr l) * (G:ℝ)^60) - prefixOverlap d p v a W m D pr l h c)) := by
  obtain ⟨m,hm,hd,D,hn,hp,hq,ht⟩ := priorRange (G := G) d p v pr l C
  let r := max D.root (cut D.prec)
  have hr : D.root ≤ r := le_max_left _ _
  have grow : Erdos366.Rho.top v.val.resPrime D.N D.prec D.root ≤
      Erdos366.Rho.top v.val.resPrime D.N D.prec r := by
    have h : (1:ℝ) < v.val.resPrime.val := by exact_mod_cast v.val.resPrime.property.one_lt
    exact mul_le_mul_of_nonneg_right
      (min_le_min le_rfl (pow_le_pow_right₀ h.le (Nat.sub_le_sub_right hr D.prec)))
      (Real.log_pos h).le
  let T : JetRange (G := G) d p v m :=
    ⟨D.N,D.prec,r,D.many,D.padded,lt_of_lt_of_le D.above hr,D.enough.trans grow,D.divides⟩
  have htop : ∀ z : LiveRun d, d.mesh.z z.val.2.2.1 * (G:ℝ)^60 ≤
      Erdos366.Rho.top v.val.resPrime T.N T.prec T.root := fun z => (ht z).trans grow
  exact ⟨m,hm,hd,T,hn,hp,le_max_right _ _,hq,htop,
    fun W => priorPrefixUB d p v a W m T pr l hd hc hG htop⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.billWithoutPrefix
#print axioms Erdos366.Skeleton.Neutral.billWithPrefix
#print axioms Erdos366.Skeleton.Neutral.prefixLate
