import SK1846End
import SK1845End
import SK1843End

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
open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField
omit [IsGalois ℚ E]
variable {p : ℕ} {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector}

variable {e : ℕ} [Fact p.Prime] {w : Fin e ≃ PPlace E p} {g : Gal(E/ℚ)}
    {D : Fin e → ZMod p → 𝓞 E} {sp : Split E p}

theorem admissible1847 (bundle : Packet1846 w g sp D) (l : L) (i : Fin e) (r : Entry L E)
    (leaf : r.leaf = l) (aut : r.aut = g)
    (lo : width r ≤ Real.log p) (hi : Real.log p ≤ width r + grain G)
    (q : Frame G δ Unit tag I t) (A : Set (Fin (batch G) → 𝓞 E))
    (state : (fromFrame1505 q).leaf.L l = domain1820 D (prior1846 e i.val) A) :
    At1845 p [r] (at1844 l (component1846 D i)) q := by
  subst l g
  apply single1845 sp (w i) q r (bundle i).1 _ lo hi
  rw [state]
  exact ((bundle i).2 A).1

theorem history1847
    (bundle : Packet1846 w g sp D)
    (F : Update1843 G δ tag I t) (valid : ∀ m q, Safe1842 m q → Added1837 m q (F m q))
    (l : L) (r : Fin e → Entry L E)
    (leaf : ∀ i, (r i).leaf = l) (aut : ∀ i, (r i).aut = g)
    (lo : ∀ i, width (r i) ≤ Real.log p) (hi : ∀ i, Real.log p ≤ width (r i) + grain G)
    (Q : ℕ → Frame G δ Unit tag I t)
    (next : ∀ i : Fin e, Q (i.val+1) = F (at1844 l (component1846 D i)) (Q i.val)) :
    (∀ j ≤ e, (fromFrame1505 (Q j)).leaf.L l =
      domain1820 D (prior1846 e j) ((fromFrame1505 (Q 0)).leaf.L l)) ∧
    ∀ i : Fin e, At1845 p [r i] (at1844 l (component1846 D i)) (Q i.val) ∧
      Added1837 (at1844 l (component1846 D i)) (Q i.val) (Q (i.val+1)) := by
  let A := (fromFrame1505 (Q 0)).leaf.L l
  have step (i : Fin e)
      (h : (fromFrame1505 (Q i.val)).leaf.L l = domain1820 D (prior1846 e i.val) A) :
      At1845 p [r i] (at1844 l (component1846 D i)) (Q i.val) ∧
        Added1837 (at1844 l (component1846 D i)) (Q i.val) (Q (i.val+1)) := by
    have ok := admissible1847 bundle l i (r i) (leaf i) (aut i) (lo i) (hi i) (Q i.val) A h
    rw [next i]
    exact ⟨ok,valid _ _ (at_safe1845 ok)⟩
  have state : ∀ j ≤ e, (fromFrame1505 (Q j)).leaf.L l =
      domain1820 D (prior1846 e j) A := by
    intro j hj
    induction j with
    | zero => simp [A,zero1846,domain1820]
    | succ j ih =>
      let i : Fin e := ⟨j,hj⟩
      have old := ih (by omega)
      have eq := alphabet1846 (step i old).2 l
      rw [at1844,ite_eq_left rfl] at eq
      refine eq.trans ?_
      change Set.range (combine1817 (component1846 D i) ((fromFrame1505 (Q j)).leaf.L l)) = _
      rw [old]
      exact ((bundle i).2 A).2
  exact ⟨state,fun i => step i (state i.val i.isLt.le)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.admissible1847
#print axioms Erdos366.Skeleton.Neutral.history1847
