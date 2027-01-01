import SK1560End
import SK1563End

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

omit [IsGalois ℚ E] in
theorem tap1564 (z : tuples1561 v j → 𝓞 E) (a : ℝ) :
    (Read.tap (up a) (fun _ => z) : Read Z.series (fun _ => Env.atom I (tuples1561 v j))) ≤
      Read.tap (up a) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp hx).2.map (fun _ => z)

theorem forced1564 (z : tuples1561 v j → 𝓞 E)
    (hκ : 0 < κ) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    (ha : 0 ≤ a) (hH : 0 ≤ H) (p : ℕ) (hp : ¬v.resPrime.val ∣ p)
    (ho : ∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 j)
    (he : ∀ g, ∀ i ∈ F g, (D g i).hi * H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => A)) (U : X → 𝓞 E) (hU : A.Typed I U)
    (hx : ∀ g, ∀ i ∈ F g,
      (arithmetic Z I (incl v) g 0 (o g i) r s ((D g i).up 0 H)).read
        (fun _ y => modO (v.resPrime.val^r) (U y)) ≤ R) :
    let S₁ := (Read.tap (up a) (fun _ => id) :
      Read Z.series (fun _ => Env.atom I (tuples1561 v j)))
    (bundle1563 Z I z F D o r s (H-a) a).right (fun _ => A) ≤
      prior213 R S₁ ⊔ Read.tap (up H) (fun _ => plus213 U z p) := by
  intro S₁
  refine Read.le_iff.mpr fun W y hy => World.sees_right.mpr ⟨hy.assigns,?_⟩
  have hS := (World.sees_prod.mp (World.sees_sup.mp hy).1).2
  unfold bundle1563
  refine World.sees_finset_sup.mpr ⟨hS.assigns,fun g _ => ?_⟩
  unfold list1563
  refine World.sees_finset_sup.mpr ⟨hS.assigns,fun i hi => ?_⟩
  have hi' := ho g i hi
  have hd : o g i + N - 1 ≤ r :=
    (Nat.sub_le_sub_right (Nat.add_le_add_right hi'.2 N) 1).trans hr
  have ht := noise1560 (Z:=Z) (g:=g) (I:=I) hκ hi'.1 hn hd hs (D g i).pos hH
    (he g i hi) ha p hp R S₁ U z hU Env.typed_atom (tap1564 Z I z a) (hx g i hi)
  exact (World.sees_right.mp (hy.mono ht)).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tap1564
#print axioms Erdos366.Skeleton.Neutral.forced1564
