import SK170Prefix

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

variable (pr : Finset Nat.Primes) (l : ℕ)

/-- The zero observation survives on both sides of the meet, even
on a letter with no runs. -/
theorem priorFloor (c : Alphabet d) :
    Probe.tap (up 0) ≤ priorJets d p v a Z M F c := by
  unfold priorJets
  generalize List.filter _ _ = R
  induction R with
  | nil => exact le_rfl
  | cons r R ih => exact le_sup_of_le_right ih

theorem overlap_nonneg (hd : modulus pr l ∣ M) (c : Alphabet d) :
    0 ≤ prefixOverlap d p v a Z M F pr l hd c := by
  let : NeZero (modulus pr l) := ⟨(modulusPositive _ _).ne'⟩
  exact Probe.cap_nonneg (le_inf (Probe.tap_le_pull _ _ _) (priorFloor d p v a Z M F c))

/-- The first half of Spectral 13339–13353 on the actual reduced reading.
The lower cut C on the auxiliary indices is arbitrary. -/
theorem commonPrefix (C : ℕ) (hc : markerClause d a) (hG : 0 < G) :
    ∃ (m : ℕ) (_ : NeZero m) (h : modulus pr l ∣ m) (D : JetRange (G := G) d p v m),
      C ≤ D.N ∧ C ≤ D.prec ∧ modulus pr l * v.val.resPrime.val ^ D.prec ∣ m ∧
      (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
      ∀ Z : ScaledModel v.val a.κ₀,
      ((reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)).read Z).UB
        ((beforePrefixes d a).read Z)
        (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c : Alphabet d,
          (Asymptotic.const Z.U (a.out.mass * (Module.finrank ℚ E : ℝ) *
            Real.log (modulus pr l) * (G:ℝ)^60) - prefixOverlap d p v a Z m D pr l h c)) := by
  obtain ⟨m,hm,hd,D,hn,hp,hq,ht⟩ := priorRange (G := G) d p v pr l C
  exact ⟨m,hm,hd,D,hn,hp,hq,ht,fun W => priorPrefixUB d p v a W m D pr l hd hc hG ht⟩

/-- No additional supply or precision assumption on a calibrated family. -/
theorem calibratedPrefix (b : Stage d) (U : ℝ) (sys : WindowPrice.System E)
    (q : ∀ g : ℕ, Plan d g) (h : calibrated d b U sys q) :
    ∀ᶠ g : ℕ in atTop, ∀ l C : ℕ,
    ∃ (m : ℕ) (_ : NeZero m) (h : modulus b.pr l ∣ m) (D : JetRange (G := g) d p v m),
      C ≤ D.N ∧ C ≤ D.prec ∧ modulus b.pr l * v.val.resPrime.val ^ D.prec ∣ m ∧
      (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (g:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) ∧
      ∀ Z : ScaledModel v.val (q g).κ₀,
      ((reducedPrior (XZ d (q g)) b.pr l (jetLoss d * (g:ℝ)^60) ((g:ℝ)^60)).read Z).UB
        ((beforePrefixes d (q g)).read Z)
        (∑ _α : Fin (q g).A, ∑ _k : Fin (batch g), ∑ c : Alphabet d,
          (Asymptotic.const Z.U ((q g).out.mass * (Module.finrank ℚ E : ℝ) *
            Real.log (modulus b.pr l) * (g:ℝ)^60) -
          prefixOverlap d p v (q g) Z m D b.pr l h c)) := by
  filter_upwards [h.2.1.2.2,eventually_gt_atTop 0] with g hc hg
  exact fun l C => commonPrefix d p v (q g) b.pr l C hc hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priorFloor
#print axioms Erdos366.Skeleton.Neutral.overlap_nonneg
#print axioms Erdos366.Skeleton.Neutral.commonPrefix
#print axioms Erdos366.Skeleton.Neutral.calibratedPrefix
