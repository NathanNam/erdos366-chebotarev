import SK1555End
import SK1543End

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


open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Finset
variable {v : FinPlace E} {κ H u w : ℝ} {Z : ScaledModel v κ}
    {g : Gal(E/ℚ)} {q N r s : ℕ} {C : Type} [Fintype C]
    (p : Readings E C G)

def jet1559 (Z : ScaledModel v κ) (g : Gal(E/ℚ)) (q r s : ℕ) (B : Set ℝ) (h : ℝ)
    (X : p.Ω → 𝓞 E) : Read Z.series (fun _ => p.env) :=
  (arithmetic Z p.out (incl v) g 0 q r s (rise 0 h B)).read
    (fun _ z => modO (v.resPrime.val^r) (X z))

theorem sees1559 (H u w : ℝ) (q r s : ℕ) (g : Gal(E/ℚ))
    (X : p.Ω → 𝓞 E) (ht : p.env.Typed p.out X) {W : World Z.series}
    (y : W.Val (fun _ => p.Ω)) :
    W.Sees (jet1559 p Z g q r s (Set.Ico u w) H X) y ↔
      W.Assigns (fun _ => p.env) y ∧
      HasCell211 Z p.out g q r s u w H W (fun j ω => X (y j ω)) := by
  have hh : p.env.Typed p.out (fun z => modO (v.resPrime.val^r) (X z)) :=
    fun _ _ e => congrArg (modO (v.resPrime.val^r)) (ht e)
  exact World.sees_read (.of_forall fun _ => hh)

theorem tap1559 (hκ : 0 < κ) (hu : 0 < u) (hH : 0 ≤ H)
    (X : p.Ω → 𝓞 E) (ht : p.env.Typed p.out X) :
    jet1559 p Z g q r s (Set.Ico u w) H X ≤ Read.tap (up H) (fun _ => X) := by
  refine Read.le_iff.mpr fun W y hy => ?_
  obtain ⟨ha,hx⟩ := World.sees_tap.mp hy
  refine (sees1559 p H u w q r s g X ht y).mpr ⟨ha,?_⟩
  apply cellExact211 Z p.out g q r s u w H hκ hu hH
  exact (World.hasTapMod_iff_at (ha.typed (.of_forall fun _ => ht)) (ha.zero.map _)).mpr hx

theorem combine1559 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (R : Read Z.series (fun _ => p.env)) {A B : Type} [Fintype A]
    (D : 𝓞 E) (huD : ∀ a : PPlace E v.resPrime.val, a.val.abv (D:E) = 1)
    (T : p.Ω → 𝓞 E) (m : A → 𝓞 E) (X : A → p.Ω → 𝓞 E)
    (F : Finset B) (n : B → 𝓞 E) (Y : B → p.Ω → 𝓞 E)
    (hT : p.env.Typed p.out T) (hX : ∀ a, p.env.Typed p.out (X a))
    (hY : ∀ b, p.env.Typed p.out (Y b))
    (hx : ∀ a, Read.tap (up H) (fun _ => X a) ≤ R)
    (hy : ∀ b ∈ F, jet1559 p Z g q r s (Set.Ico u w) H (Y b) ≤ R)
    (ht : ∀ y, D * T y = (∑ a, m a * X a y) + ∑ b ∈ F, n b * Y b y) :
    jet1559 p Z g q r s (Set.Ico u w) H T ≤ R := by
  refine Read.le_iff.mpr fun W y hy₀ => ?_
  refine (sees1559 p H u w q r s g T hT y).mpr ⟨hy₀.assigns,?_⟩
  refine supply1555 hκ hq hn hr hs hu hH he D huD (fun j ω => T (y j ω)) m
    (fun a j ω => X a (y j ω)) F n (fun b j ω => Y b (y j ω)) ?_ ?_ (fun j ω => ht (y j ω))
  · intro a
    exact ((sees1559 p H u w q r s g (X a) (hX a) y).mp
      (hy₀.mono ((tap1559 p hκ hu hH (X a) (hX a)).trans (hx a)))).2
  · intro b hb
    exact ((sees1559 p H u w q r s g (Y b) (hY b) y).mp (hy₀.mono (hy b hb))).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jet1559
#print axioms Erdos366.Skeleton.Neutral.sees1559
#print axioms Erdos366.Skeleton.Neutral.tap1559
#print axioms Erdos366.Skeleton.Neutral.combine1559
