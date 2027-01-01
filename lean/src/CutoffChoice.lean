import CutoffCosts
import VolEnd

/-! A common truncation chosen after the degree. Only the basis approximation
is taken after that truncation. No bound on the number of its mesh cells
or its right endpoint enters the downstream estimates. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

def Approximable (D : Inputs x y P S L n) (H : ℝ) (m : ℕ) : Prop :=
  ∃ (F : ℕ → D.Plans) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ),
    (∀ l, (F l).c = D.flag.c) ∧ (∀ l, (F l).d = D.flag.d) ∧
    (∀ (τ : K →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((F l).old i a)) atTop (𝓝 (X τ i a))) ∧
    D.Ideal X ∧ (∀ τ, Inputs.idealHS2 X τ < (H * (n:ℝ)^m)^2)

def residueRate (B : ℝ) (j k n : ℕ) : ℝ :=
  B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2

def archRate (C : ℝ) (j M n : ℕ) : ℝ :=
  C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2)

def Under (f : ℕ → ℝ) (a v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, f l ≤ (a+ε)*v

theorem under_of_limit {f : ℕ → ℝ} {a b v : ℝ}
    (h : Tendsto f atTop (𝓝 b)) (hb : b ≤ a*v) (hv : 0 < v) :
    Under f a v := fun _ hε => eventually_below h hb hv hε

def AtCost (D : Inputs x y P S L n) (C B T A H : ℝ) (m j M k : ℕ) (η : ℝ) : Prop :=
  Approximable D H m ∧
    (∑ i, R (counts D.marked i)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2 ∧
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤ (T/n + η/4) * cubic K n ∧
    residue D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤ (residueRate B j k n + η) * cubic K n ∧
    archError D.build.data (target K n) ≤ (archRate C j M n + η) * cubic K n

theorem atCost_ideal {D : Inputs x y P S L n} (h : AtCost D C B T A H m j M k η) :
    IdealBounds x y C B T A H m j M k n η := by
  obtain ⟨⟨F,X,hc,hd,ht,hi,hn⟩,ha,h₁,h₂,h₃⟩ := h
  exact ⟨P,S,L,inferInstance,inferInstance,inferInstance,D,F,X,hc,hd,ht,hi,hn,ha,h₁,h₂,h₃⟩

theorem common_cutoff {p q : ℕ} (D : ℕ → Inputs x y P S L n)
    (hη : 0 < η) (hp : Fintype.card P ≤ p*n) (hq : Fintype.card L ≤ q*n)
    (hbase : ∀ᶠ l in atTop, 1 ≤ (D l).mesh.z 0)
    (ha : ∀ N : ℕ, ∃ l ≥ N, Approximable (D l) H m)
    (h₁ : ∀ᶠ l in atTop, dispersion (D l).build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (T/n + η/4) * cubic K n)
    (h₂ : Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate B j k n) (cubic K n))
    (h₃ : Under (fun l => archError (D l).build.data (target K n))
      (archRate C j M n) (cubic K n)) :
    ∀ N : ℕ, ∃ l ≥ N, AtCost (D l) C B T ((p:ℝ)*q) H m j M k η := by
  intro N
  obtain ⟨v,hv⟩ := eventually_atTop.1 (hbase.and (h₁.and ((h₂ η hη).and (h₃ η hη))))
  obtain ⟨l,hl,h⟩ := ha (max N v)
  obtain ⟨hz,hd,hr,hc⟩ := hv l ((le_max_right _ _).trans hl)
  exact ⟨l,(le_max_left _ _).trans hl,h,leaf_mass (D l) hz hp hq,hd,hr,hc⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms under_of_limit
#print axioms atCost_ideal
#print axioms common_cutoff
