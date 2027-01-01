import SK172Whole
import SK172Family
import SK172Group
import SK172Contact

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

open Global366.RealLocal
variable (q : ∀ g : ℕ, Plan d g)
  (i : ↥d.positiveMass) (l : L)

/-- Fix the nominal family before the height. Uniqueness of the
strictly separated band list removes dependence of the scalar
threshold on g. The enlarged windows still vary with the plan. -/
theorem actualLeaf (h : geometry d q) :
    ∀ᶠ g : ℕ in atTop, ∀ (W : ScaledModel v.val (q g).κ₀) (α : Fin (q g).A)
      (b : Fin (batch g)),
    let a := q g
    let T := jetLoss d * (g:ℝ)^60
    ((oneLeaf d a α i b l T).read W).UB ⊥
      (Asymptotic.const W.U ((∑ j : leafSites (a.current i) l,
        logSize (expanded d l j.val.2.2 a.κ₀ a.pos g) * (a.tag l).mass * T) -
        (a.tag l).mass * (fullContactAt (d.mesh.z 0) d.mesh.M v
           (SlotEnergy.indicator d.marked i.val l) / share d l))) := by
  obtain ⟨_,_,_,hplans⟩ := h.1
  obtain ⟨m,hm⟩ := hplans.exists
  let A := (q m).current i
  let B := leafB d A l
  let σ := leafG A l
  have hB := leafPieces d (q m) l i hm.1 v.val
  have hid := leafContacts d p v i l (reportBands v.val.resPrime B) σ hB
    (leafMarks d (q m) l i hm.1 v.val.resPrime)
  obtain ⟨C,hC,hcost⟩ := familyCost p v B σ hB
  filter_upwards [hplans, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with g hg h1 hgt
  intro W α b
  let a := q g
  let T := jetLoss d * (g:ℝ)^60
  let t := a.pkt α (.inl (.inl i))
  have hh : C < T := by
    have hg' : (1:ℝ) ≤ g := by exact_mod_cast h1
    apply hgt.trans_le
    calc
      (g:ℝ) ≤ (g:ℝ)^60 := by
        simpa only [pow_one] using pow_le_pow_right₀ hg' (by decide : 1 ≤ 60)
      _ ≤ T := le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  let D := fun j : leafSites A l => expanded d l j.val.2.2 a.κ₀ a.pos g
  have hh' := hcost W (a.tag l) a.pos (t.leaf l b) (t.ht l b) D
    (fun j => nominalLe d l j.val.2.2 a.pos g) T hh
  rw [hid] at hh'
  let testAt (V : Labels E L) :=
    ∑ j : leafSites V l,
      let f := RingOfIntegers.mapRingHom j.val.2.1.toRingHom
      WindowPrice.Test.win (WindowPrice.Win.marker (a.tag l) (fun w => f (t.leaf l b w))
        (fun _ _ he => congrArg f (t.ht l b he))) (expanded d l j.val.2.2 a.κ₀ a.pos g) T
  let costAt (V : Labels E L) := ∑ j : leafSites V l,
    logSize (expanded d l j.val.2.2 a.κ₀ a.pos g) * (a.tag l).mass * T
  change ((testAt ((q g).current i)).read W).UB ⊥ (Asymptotic.const W.U
    (costAt ((q g).current i) - (a.tag l).mass * (fullContactAt (d.mesh.z 0) d.mesh.M v
      (SlotEnergy.indicator d.marked i.val l) / share d l)))
  rw [current_unique d (q g) (q m) hg.1 hm.1 i]
  exact hh'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualLeaf
