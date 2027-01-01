import SK1678End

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


open Erdos366.Skeleton.BasisUse Finset
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 1300000
set_option maxRecDepth 14500
variable {p : ℕ} {m : ℕ} {A B Ω : Type} [Fintype A] [Fintype B]
    (W : Matrix (Fin m) A (𝓞 E)) (U : Matrix (Fin m) B (𝓞 E))
    (X : A → Ω → 𝓞 E) (Y : B → Ω → 𝓞 E)

def row1702 (i : Fin m) (ω : Ω) :=
  (∑ x, W i x * X x ω) + ∑ y, U i y * Y y ω

theorem split1702 (hp : p.Prime) (r : ℕ)
    {mark : A → Prop} {h : Fin m → ℝ} {w : ℝ} {b : Fin m → E}
    (useb : forwardUse p W U mark h w b) :
    ∃ (c : Fin m → ModO E (p^r)) (l : A → ModO E (p^r)) (t : B → ModO E (p^r)), ∀ ω,
      (∑ i ∈ univ.filter (fun i => w ≤ h i), c i * modO (p^r) (row1702 W U X Y i ω)) +
        (∑ x ∈ univ.filter mark, l x * modO (p^r) (X x ω)) +
        (∑ y, t y * modO (p^r) (Y y ω)) =
      ∑ i, red1664 hp r (b i) * modO (p^r) (row1702 W U X Y i ω) := by
  obtain ⟨c,z,hc,hz,_,_⟩ := forward1664 hp r useb
  let l (x : A) := ∑ i, z i * modO (p^r) (W i x)
  let t (y : B) := ∑ i, z i * modO (p^r) (U i y)
  refine ⟨c,l,t,fun ω => ?_⟩
  have trunc :
      (∑ i ∈ univ.filter (fun i => w ≤ h i), c i * modO (p^r) (row1702 W U X Y i ω)) =
      ∑ i, c i * modO (p^r) (row1702 W U X Y i ω) := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hno
    have lt : h i < w := lt_of_not_ge fun e => hno (mem_filter.mpr ⟨hi,e⟩)
    rw [(hc i).2 lt,zero_mul]
  have marked : (∑ x ∈ univ.filter mark, l x * modO (p^r) (X x ω)) =
      ∑ x, l x * modO (p^r) (X x ω) := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn
    have eq : l x = 0 := hz x (fun e => hn (mem_filter.mpr ⟨hx,e⟩))
    rw [eq,zero_mul]
  rw [trunc,marked,add_assoc]
  simp_rw [fun i => (hc i).1,add_mul,sum_add_distrib]
  apply congrArg (_ + ·)
  simp only [l,t,row1702,map_add,map_sum,map_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact congrArg₂ (· + ·) sum_comm sum_comm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row1702
#print axioms Erdos366.Skeleton.Neutral.split1702
