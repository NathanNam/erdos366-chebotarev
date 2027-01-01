import SK402Power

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
variable {ν μ F X I B : Type} [Field F] [Field B]
    [Finite X] [Nonempty X] [Fintype I] (Y : Trial F μ X) (s : I → Plane)
    (q : I → X → MvPolynomial ν F) (hq : ∀ i x, q i x ∈ intPoly ν F)
set_option maxHeartbeats 5900000

variable [Finite ν] (a : Arena F B) (p : PriceAt B) (w : ν → ℝ)

theorem body402 (h : ∀ i x, p.av (a.eval w (q i x)) ≤ 1) :
    (trial402 Y s q hq).body a p w =
      Body.view p.lab Y.tap +
      ∑ i, (Leg.power p.lab (fun x => a.eval w (q i x))).atSite (s i) := by
  change Body.view p.lab Y.tap +
    (∑ i : I, ((trial402 Y s q hq).leg a p w i).atSite (s i)) = _
  exact congrArg (Body.view p.lab Y.tap + ·)
    (Finset.sum_congr rfl (fun i _ => congrArg (fun t : Leg p.lab X => t.atSite (s i))
      (leg402 Y s q hq a p w i (h i))))

theorem price402 (y : I → X → B) (c : B) (hc : p.av c = 1)
    (hy : ∀ i x, p.av (y i x) ≤ 1)
    (he : ∀ i x, a.eval w (q i x) = c * y i x) :
    (trial402 Y s q hq).price a p w =
      (Body.view p.lab Y.tap + ∑ i, (Leg.power p.lab (y i)).atSite (s i)).cost Y.env := by
  have h (i : I) (x : X) : p.av (a.eval w (q i x)) ≤ 1 := by
    rw [he,map_mul,hc,one_mul]
    exact hy i x
  have hs (i : I) :
      Leg.power p.lab (fun x => a.eval w (q i x)) = Leg.power p.lab (y i) := by
    have he' : (fun x => a.eval w (q i x)) = c • y i := funext (he i)
    rw [he']
    have ha : p.lab.av c = p.lab.av 1 := hc.trans (map_one p.av).symm
    simpa only [one_smul] using (Leg.power_smul_eq (L:=p.lab) ha (y i))
  rw [Trial.price,body402 Y s q hq a p w h]
  simp_rw [hs]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.body402
#print axioms Erdos366.Skeleton.Neutral.price402
