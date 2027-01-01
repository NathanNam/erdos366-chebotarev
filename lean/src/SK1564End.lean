import SK1564Force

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
set_option maxHeartbeats 6200000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
   {B : Type} {j N r s : ℕ} {a H : ℝ}
   (F : Gal(E/ℚ) → Finset B) (D : Gal(E/ℚ) → B → Band) (o : Gal(E/ℚ) → B → ℕ)
   {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem fresh1564 (sp : Split E v.resPrime.val) (hκ : 0 < κ)
    (hj : 1 ≤ j) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    (ha : 0 ≤ a) (hab : a ≤ H) (p : ℕ) (hp : ¬v.resPrime.val ∣ p)
    (ho : ∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 j)
    (sep : ∀ g, ∀ i ∈ F g, ∀ l ∈ F g, i ≠ l → Disjoint (D g i : Set ℝ) (D g l : Set ℝ))
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ F g, (D g i : Set ℝ) ⊆ b)
    (he : ∀ g, ∀ i ∈ F g, (D g i).hi * H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => A)) (U : X → 𝓞 E) (hU : A.Typed I U)
    (hx : ∀ g, ∀ i ∈ F g,
      (arithmetic Z I (incl v) g 0 (o g i) r s ((D g i).up 0 H)).read
        (fun _ y => modO (v.resPrime.val^r) (U y)) ≤ R) :
    ∃ (z : tuples1561 v j → 𝓞 E) (S₁ T : Read Z.series (fun _ => Env.atom I (tuples1561 v j))),
      (∀ y (σ : E →+* ℂ), ‖σ (z y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis E) * (v.resPrime.val:ℝ)^j) ∧
      Read.tap (up a) (fun _ => z) ≤ S₁ ∧
      T.right (fun _ => A) ≤ prior213 R S₁ ⊔ Read.tap (up H) (fun _ => plus213 U z p) ∧
      (S₁ ⊔ T).cost - S₁.cost =
        Asymptotic.const Z.U (I.mass * ((H-a) * ∑ g, ∑ i ∈ F g, o g i * (D g i).len)) := by
  obtain ⟨z,hz,proj⟩ := representatives1561 v sp j
  let S₁ := (Read.tap (up a) (fun _ => id) :
    Read Z.series (fun _ => Env.atom I (tuples1561 v j)))
  refine ⟨z,S₁,bundle1563 Z I z F D o r s (H-a) a,hz,tap1564 Z I z a,
    forced1564 Z I F D o z hκ hn hr hs ha (ha.trans hab) p hp ho he R U hU hx,?_⟩
  refine exact1563 Z I z F D o sp (proj r) hκ hj hn hr hs ha (sub_nonneg.mpr hab)
    (fun g i hi => (ho g i hi).2) sep hb ?_
  intro g i hi
  exact (mul_le_mul_of_nonneg_left (sub_le_self H ha)
    ((D g i).pos.trans (D g i).lt).le).trans (he g i hi)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fresh1564
