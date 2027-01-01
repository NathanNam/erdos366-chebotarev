import SK1675Force
import SK1674End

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


open MeasureTheory Finset OAI.NumberTheory.Beal.Profile 
open Erdos366.BatchGate Erdos366.Action Erdos366.Rho Erdos366.SplitDigits
open Erdos366.Columns Erdos366
set_option maxRecDepth 17500
set_option maxHeartbeats 990000
attribute [local instance] finite1672 nonempty1672
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
   {B : Type} {j N r s : ℕ} {a H : ℝ} (Q : Finset ℕ)
   (F : Gal(E/ℚ) → Finset B) (D : Gal(E/ℚ) → B → Band) (o : Gal(E/ℚ) → B → ℕ)
   (t : Gal(E/ℚ) → B → ℝ)
   {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem fresh1675 (sp : Split E v.resPrime.val) (hκ : 0 < κ)
    (hj : 1 ≤ j) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    (ha : 0 ≤ a) (p : ℕ) (hp : ¬v.resPrime.val ∣ p)
    (hQ : ∀ q ∈ Q, q ≠ 0 ∧ q ≠ v.resPrime.val)
    (hpQ : ∀ x : residueSlots1672 E Q, residueMap x.2.val (p:𝓞 E) ≠ 0)
    (ho : ∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 j)
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ F g, (D g i : Set ℝ) ⊆ b)
    (ht : ∀ g, ∀ i ∈ F g, t g i ∈ Set.Icc a H)
    (he : ∀ g, ∀ i ∈ F g, (D g i).hi * t g i ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => A)) (U : X → 𝓞 E) (hU : A.Typed I U)
    (w : residueSlots1672 E Q → ℝ) (hw : ∀ x, w x ∈ Set.Icc a H)
    (hy : ∀ x, Read.tap (up (w x)) (fun _ y => residueMap x.2.val (U y)) ≤ R)
    (hx : ∀ g, ∀ i ∈ F g,
      (arithmetic Z I (incl v) g 0 (o g i) r s ((D g i).up 0 (t g i))).read
        (fun _ y => modO (v.resPrime.val^r) (U y)) ≤ R) :
    ∃ (z : codes1672 v j Q → 𝓞 E) (S₁ T : Read Z.series (fun _ => Env.atom I (codes1672 v j Q))),
      (∀ y (σ : E →+* ℂ), ‖σ (z y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis E) * ((v.resPrime.val:ℝ)^j * ∏ q ∈ Q, (q:ℝ))) ∧
      Read.tap (up a) (fun _ => z) ≤ S₁ ∧
      T.right (fun _ => A) ≤ prior213 R S₁ ⊔ Read.tap (up H) (fun _ => plus213 U z p) ∧
      (S₁ ⊔ T).cost - S₁.cost =
        Asymptotic.const Z.U (I.mass * ((∑ g, area1668 (F g) (D g) (o g) (fun i => t g i - a) j) +
          ∑ x : residueSlots1672 E Q, (w x - a) * Real.log (Nat.card (rf186 x.2.val)))) := by
  obtain ⟨z,hz,proj,res⟩ := project1672 v j Q sp hQ
  let S₁ := (Read.tap (up a) (fun _ => id) :
    Read Z.series (fun _ => Env.atom I (codes1672 v j Q)))
  refine ⟨z,S₁,bundle1673 Z I Q z F D o r s (fun g i => t g i - a) a ⊔
    residues1673 Z I Q j w,hz,tap1675 Z I Q z a,?_,?_⟩
  · have hjets := jets1675 Z I Q F D o t z hκ hn hr hs ha p hp ho ht he R U hU hx
    have hres := residue1674 Z I Q j z res p hpQ R U hU w (fun x => (hw x).2) hy S₁
    refine Read.le_iff.mpr fun W y hW => World.sees_right.mpr ⟨hW.assigns,World.sees_sup.mpr ⟨?_,?_⟩⟩
    · exact (World.sees_right.mp (hW.mono hjets)).2
    · exact (World.sees_right.mp (hW.mono hres)).2
  · have he' (g) (i) (hi : i ∈ F g) :
        (D g i).hi * (t g i - a) ≤ Erdos366.Rho.top v.resPrime N r s :=
      (mul_le_mul_of_nonneg_left (sub_le_self (t g i) ha)
        ((D g i).pos.trans (D g i).lt).le).trans (he g i hi)
    have eq := exact1673 Z I Q z F D o sp (proj r) (fun x => w x - a)
      (fun x => sub_nonneg.mpr (hw x).1) hκ hj hn hr hs ha
      (fun g i hi => sub_nonneg.mpr (ht g i hi).1) (fun g i hi => (ho g i hi).2) hb he'
    simp only [sub_add_cancel] at eq
    exact eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fresh1675
