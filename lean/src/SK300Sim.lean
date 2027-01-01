import SK297End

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 8500000

open OAI.NumberTheory.Transcendence
open scoped BigOperators

/-- Multiplying tensor coordinates by a product of integral factors
is allowed on a whole family, even when it no longer splits. -/
theorem diagonal300 {R : Subring B}
    (a b : X → Y.gears.idx → B) (g : ∀ s, Y.idx s → R)
    (h : ∀ x i, b x i = a x i * ∏ s, (g s (i s) : B)) :
    Fam.Sim R (⟨Y.gears.idx,Y.gears.lay,a⟩ : Fam B X)
      (⟨Y.gears.idx,Y.gears.lay,b⟩ : Fam B X) := by
  let L := Y.gears.lay
  let := Fintype.ofFinite Y.gears.idx
  let e : Y.gears.idx → R := fun i => ∏ s, g s (i s)
  have he : L.Pure e :=
    Layout.pure_tpi (D:=fun s => Layout.atom (Y.site s) (Y.idx s)) (T:=g)
      (fun s => (Layout.at_atom (Y.site s) (g s)).pure)
  have hd : (L.prod L).Pure (fun p => if p.1 = p.2 then (1:R) else 0) :=
    Layout.pure_eq (L.local_fst L) (L.local_snd L)
  refine Fam.sim_iff.mpr ⟨_,hd.mul (he.pull (L.local_snd L)),fun x j => ?_⟩
  change b x j = ∑ i : Y.gears.idx, a x i * (↑((if i = j then (1:R) else 0) * e j) : B)
  simp [h,e,apply_ite (fun x : R => (x:B))]

theorem lower300 (L : PriceModel) (a b : X → Y.gears.idx → L.K)
    (g : ∀ s, Y.idx s → L.K)
    (hg : ∀ s i, L.av (g s i) ≤ 1)
    (h : ∀ x i, b x i = a x i * ∏ s, g s (i s))
    (W : Body L X) (ha : (⟨Y.gears.idx,Y.gears.lay,a⟩ : Fam L.K X) ∈ W.lower) :
    (⟨Y.gears.idx,Y.gears.lay,b⟩ : Fam L.K X) ∈ W.lower := by
  have hs := diagonal300 Y (R:=L.int) a b (fun s i => ⟨g s i,hg s i⟩) h
  have ht := (W.out_gen.sim ha).trans hs
  rw [W.out_gen]
  exact ht


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.diagonal300
#print axioms Erdos366.Skeleton.Neutral.lower300
