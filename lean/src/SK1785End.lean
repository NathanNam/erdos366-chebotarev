import SK1784End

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


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 650000
set_option maxRecDepth 11000
omit [IsGalois ℚ E]
variable (p : Plan d G) (U : Appendix1784 d p) (Q : TestPrice E)
    {v : FinPlace E} {κ e : ℝ} {C : Type} [Fintype C] (j : C → Alphabet d)

def cheap1785 (Q : TestPrice E) (v : FinPlace E) (κ e : ℝ) : Prop :=
  ∀ a c {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {g : Y → (p.pkt a c).Ω}
    (loc : B.Local (p.pkt a c).env g) (T : Test E B),
    (∀ Z : ScaledModel v κ, ((tapped d p a c).pull loc).read Z ≤ T.read Z) →
    Q.cost (T + (U.extra a c).pull loc) ≤ Q.cost T + e

omit [NumberField E] in
theorem sum1785 {Y J : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    (T₀ : Test E B) (f : J → Test E B) (s : Finset J)
    (h : ∀ b ∈ s, ∀ T : Test E B, Q.cost (T₀ + T + f b) ≤ Q.cost (T₀ + T) + e) :
    ∀ T, Q.cost (T₀ + T + ∑ b ∈ s, f b) ≤ Q.cost (T₀ + T) + s.card * e := by
  intro T
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have prev := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have nxt := h j (Finset.mem_insert_self ..) (T + ∑ b ∈ s, f b)
    rw [← add_assoc T₀ T] at nxt
    rw [Finset.sum_insert hj,add_comm (f j),← add_assoc,Finset.card_insert_of_notMem hj,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact nxt.trans (add_le_add_left prev _)

theorem total1785 (hq : Q.At v κ) (hc : cheap1785 d p U Q v κ e) :
    let r := restrictTo d p j
    ∀ T : Test E r.env,
    Q.cost (r.background + T) ≤ Q.cost (r.background + extra1784 d p U j + T) ∧
    Q.cost (r.background + extra1784 d p U j + T) ≤
      Q.cost (r.background + T) + (p.A:ℝ) * Fintype.card C * e := by
  intro r T
  rw [add_right_comm r.background _ T]
  constructor
  · apply hq.cost_le
    intro Z
    rw [Test.read_add Z (r.background + T)]
    exact le_sup_left
  · have per (a : Fin p.A) (c : C) (V : Test E r.env) :
        Q.cost (r.background + V + (show Test E r.env from project d p j a c (U.extra a (j c)))) ≤
          Q.cost (r.background + V) + e := by
      apply hc a (j c) (B:=r.env) (g:=fun w : r.Ω => w (a,c)) (fun _ _ _ h => h (a,c))
      intro Z
      rw [Test.read_add]
      refine le_trans ?_ le_sup_left
      change (project d p j a c (tapped d p a (j c))).read Z ≤
        (∑ x, ∑ z, project d p j x z (tapped d p x (j z))).read Z
      simp only [Test.read_sum]
      exact le_trans (Finset.le_sup (f:=fun z => (project d p j a z
        (tapped d p a (j z))).read Z) (Finset.mem_univ c))
        (Finset.le_sup (f:=fun x => Finset.univ.sup fun z => (project d p j x z (tapped d p x (j z))).read Z) (Finset.mem_univ a))
    unfold extra1784
    rw [mul_assoc]
    have h := sum1785 Q r.background
      (fun a => ∑ c, project d p j a c (U.extra a (j c))) Finset.univ
      (e:=(Fintype.card C:ℝ)*e) (fun a _ => by
        simpa only [Finset.card_univ] using sum1785 Q r.background
          (fun c => project d p j a c (U.extra a (j c))) Finset.univ (fun c _ => per a c)) T
    simpa only [Finset.card_univ,Fintype.card_fin] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cheap1785
#print axioms Erdos366.Skeleton.Neutral.sum1785
#print axioms Erdos366.Skeleton.Neutral.total1785
