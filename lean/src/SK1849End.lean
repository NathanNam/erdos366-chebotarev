import SK1847End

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

omit [Fintype L] in
theorem placed1849 [Fact p.Prime] {R : List (Entry L E)} {m : L → Section1817 E}
    (w : PPlace E p) (sp : Split E p) (pl : Placed G p R)
    (gen : ∀ l, ready1817 sp w (used R l) (m l)) :
    ∃ hv : Split E w.val.resPrime.val,
      Placed G w.val.resPrime.val R ∧ ∀ l, ready1817 hv (over w.val) (used R l) (m l) := by
  rcases w with ⟨v,rfl⟩
  exact ⟨sp,pl,gen⟩

theorem cleared1849 [Fact p.Prime] {R : List (Entry L E)} {m : L → Section1817 E}
    (q : Frame G δ Unit tag I t) (sp : Split E p) (w : PPlace E p)
    (clear : ∀ l, clear1817 sp w (used R l) (m l) ((fromFrame1505 q).leaf.L l)) :
    Cleared1837 m R w.val q := by
  rcases w with ⟨v,rfl⟩
  cases q with
  | mk ds _ _ _ _ _ _ =>
    change ∀ sp' : Split E v.resPrime.val, ∀ a l,
      clear1817 sp' (over v) (used R l) (m l) ((ds a).L l)
    rintro sp' ⟨⟩ l
    exact clear l

theorem common1849 [Fact p.Prime] {e : ℕ} {w : Fin e ≃ PPlace E p}
    {g : Gal(E/ℚ)} {D : Fin e → ZMod p → 𝓞 E} {sp : Split E p}
    (bundle : Packet1846 w g sp D)
    (l : L) (r : Fin e → Entry L E)
    (leaf : ∀ i, (r i).leaf = l) (aut : ∀ i, (r i).aut = g)
    (lo : ∀ i, width (r i) ≤ Real.log p) (hi : ∀ i, Real.log p ≤ width (r i) + grain G)
    (i : Fin e) :
    let m := fun j => at1844 l (component1846 D j)
    (∃ hv : Split E (w i).val.resPrime.val,
      Placed G (w i).val.resPrime.val [r i] ∧
      ∀ b, ready1817 hv (over (w i).val) (used [r i] b) (m i b)) ∧
    ∀ (F : Update1843 G δ tag I t), (∀ b q, Safe1842 b q → Added1837 b q (F b q)) →
      ∀ Q : ℕ → Frame G δ Unit tag I t, (∀ j : Fin e, Q (j.val+1) = F (m j) (Q j.val)) →
        Cleared1837 (m i) [r i] (w i).val (Q i.val) ∧ Added1837 (m i) (Q i.val) (Q (i.val+1)) := by
  intro m
  have active : ready1817 sp (w i) {(r i).aut} (component1846 D i) := by
    rw [aut]
    exact (bundle i).1
  obtain ⟨pl,hr⟩ := read_single1844 sp (w i) (r i) active (lo i) (hi i)
  rw [leaf i] at hr
  refine ⟨placed1849 (w i) sp pl hr,?_⟩
  intro F valid Q step
  have path := history1847 bundle F valid l r leaf aut lo hi Q step
  refine ⟨cleared1849 _ sp (w i) ?_,(path.2 i).2⟩
  intro b
  dsimp only [m]
  rw [used_single,leaf,aut,at1844]
  by_cases h : b = l
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl,path.1 i.val i.isLt.le]
    exact ((bundle i).2 _).1
  · rw [ite_eq_right h,ite_eq_right h]
    exact empty_clear1844 sp (w i) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.placed1849
#print axioms Erdos366.Skeleton.Neutral.cleared1849
#print axioms Erdos366.Skeleton.Neutral.common1849
