import BP78Fallback
import BP78Fill

namespace Erdos366.CollisionGate
open NumberField Matrix Erdos366.RingGate.Projection
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E V X : Type} [Field E] [NumberField E] [Fintype V] [Fintype X] [Nonempty X]
    {p b r : ℕ} [Fact p.Prime]

def Selected (φ : V → 𝓞 E →+* ZMod p) (a : X → Fin b → 𝓞 E)
    (hr : r ≤ b) (A : ℕ) (R : ℝ) :=
  let D := (p : ℝ) ^ (Fintype.card V*r)
  let seedSpace (F : Type) [Field F] [Fintype F] : Fintype (V → Seed F b) := inferInstance
  letI := seedSpace (ZMod p)
  let q := fun g x => project hr g (reduced φ (a x))
  (∀ x y, x ≠ y →
    (∑ g : V → Seed (ZMod p) b, hit (q g x) (q g y)) /
      (Fintype.card (V → Seed (ZMod p) b) : ℝ) =
        ratio p b r ^ Fintype.card V) ∧
  D * ratio p b r ^ Fintype.card V ≤ 1 ∧ ∃ g M, Realizes φ A g M ∧
    let k := (misses (onLetters φ hr M ∘ a):ℝ)
    k * Fintype.card X ≤ D * (D-1) ∧
    ∃ u : (V → Fin r → ZMod p) → Fin b → 𝓞 E,
      Function.RightInverse u (onLetters φ hr M) ∧ Function.Injective u ∧
      (∀ y, radius (u y) R ∨ box p (u y)) ∧
      (∑ y, energy (u y)) ≤ D*R^2 + k * boxCost E b p ∧
      ∀ t : ℝ, D*Real.exp t ≤ Fintype.card X →
        k ≤ D*Real.exp (-t) ∧
        (∑ y, energy (u y)) / D ≤ R^2 + Real.exp (-t) * boxCost E b p

/-- From an actual finite family of short vectors to a single bounded integral
matrix and a full set of representatives for the final digits. -/
theorem collision_system (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ)
    (hb : 0 < b) (hr : r ≤ b) (a : X → Fin b → 𝓞 E) (inj : Function.Injective a)
    (R : ℝ) (hR : 0 ≤ R) (inside : ∀ x, energy (a x) ≤ R^2)
    (small : (2*R)^Fintype.card (E →+* ℂ) < p)
    (A : ℕ) (hA : 0 < A) (co : Nat.Coprime A p) :
    Selected φ a hr A R := by
  let z := fun x => reduced φ (a x)
  have rad (x : X) := small_coord hR (inside x)
  have sep : distinctAt z := fun x y ne v =>
    survives (φ v) (inj.ne ne) (rad x) (rad y) small
  have law := projection_law hb hr z sep
  rw [ZMod.card] at law
  obtain ⟨freq,upper,g,good⟩ := law
  obtain ⟨M,lift⟩ := lift_matrix φ h A hA co g
  refine ⟨freq,upper,g,M,lift,?_⟩
  have eq : onLetters φ hr M ∘ a = fun x => project hr g (z x) :=
    funext fun x => read_lift lift hr (a x)
  rw [← eq] at good
  let D := (p:ℝ) ^ (Fintype.card V*r)
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have d : 0 < D := pow_pos hp _
  obtain ⟨u,rt,one,size,cost⟩ := fill a (onLetters φ hr M)
    (fun x => radius x R ∨ box p x) energy (R^2) (boxCost E b p) (sq_nonneg _)
    (fun x => ⟨Or.inl (rad x),inside x⟩) (fun y => by
      obtain ⟨x,hx,hb',hc⟩ := fallback h lift hr y
      exact ⟨x,hx,Or.inr hb',hc⟩)
  rw [target_size,ZMod.card,Nat.cast_pow] at cost
  refine ⟨good,u,rt,one,size,cost,fun t ht => ?_⟩
  have km := miss_budget d (Nat.cast_nonneg _) good ht
  refine ⟨km,(div_le_iff₀ d).mpr (cost.trans ?_)⟩
  have w := mul_le_mul_of_nonneg_right km (box_nonneg E b p)
  change D * R^2 + _ ≤ _ * D
  linarith only [w]

end
end Erdos366.CollisionGate
