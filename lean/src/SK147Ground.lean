import SK147Base

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)
variable {C : Type} [Fintype C] (r : Readings E C G)

def component (i : Fin r.A) (z : Fin (batch G)) (c : C) (u : r.Ω) :=
  ∑ a, r.mix i a * r.value a z c u

theorem componentTyped (i : Fin r.A) (z : Fin (batch G)) (c : C) :
    r.env.Typed r.out (component r i z c) := by
  intro w w' h
  exact Finset.sum_congr rfl fun a _ => congrArg (r.mix i a * ·) (r.typed a z c h)

theorem signalUnit (i : Fin r.A) (z : Fin (batch G)) (c : C)
    (g : C → 𝓞 E) (hg : ∀ t, g t = if c = t then 1 else 0) :
    signal r i z g = component r i z c := by
  funext w
  unfold signal component
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [hg, ite_mul, mul_ite]

def componentTap (i : Fin r.A) (z : Fin (batch G)) (c : C) : WindowPrice.Tap E r.env :=
  ⟨.full r.out, component r i z c, componentTyped r i z c, 0⟩

theorem groundComponents :
    ground r = ∑ i, ∑ z, ∑ c, WindowPrice.Test.tap (componentTap r i z c) (r.floor i) := by
  unfold ground
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (fun t => WindowPrice.Test.tap t (r.floor i))
  apply WindowPrice.Tap.ext
  · rfl
  · exact signalUnit r i z c _ fun _ => rfl
  · rfl

def oneGround (i : Fin p.A) (z : Fin (batch G)) (c : Alphabet d) :
    WindowPrice.Test E (XZ d p).env :=
  WindowPrice.Test.tap (componentTap (XZ d p) i z c) (p.floor i)

theorem pullGround (j : C → Alphabet d) :
    (ground (restrictTo d p j)).pull (selectLocal d p j) =
    ∑ i, ∑ z, ∑ c, oneGround d p i z (j c) := by
  erw [groundComponents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rfl

theorem splitGround : ground (XZ d p) =
    (ground (first d p)).pull (takeFirst_local d p) +
      (ground (spare d p)).pull (takeSpare_local d p) := by
  refine Eq.trans (groundComponents _) (Eq.trans ?_ (congrArg₂ (· + ·)
    (pullGround d p (onX d)).symm (pullGround d p (onZ d)).symm))
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => splitLetters d (oneGround d p i z)

theorem splitBase (pr : Finset Nat.Primes) (l : ℕ) :
    base (XZ d p) pr l = (base (first d p) pr l).pull (takeFirst_local d p) +
      (base (spare d p) pr l).pull (takeSpare_local d p) := by
  unfold base
  simp only [background_split,splitWindows,splitPrefixes,splitGround,map_add]
  ac_rfl

end
end Erdos366.Skeleton.Neutral
