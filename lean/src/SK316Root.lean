import SK309End
import Mathlib.RingTheory.RootsOfUnity.Minpoly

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge

omit [IsGalois ℚ E] in
theorem cofinal316 (D : Mesh) {ρ : ℝ} (hr : 1 < ρ)
    {F : FinPlace E → Prop} (hf : ∀ᶠ v in cofinite, F v) :
    ∀ᶠ j : ℕ in atTop, ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      F v := by
  let bad := {v : FinPlace E | ¬ F v}
  have hb : bad.Finite := hf
  let K := hb.toFinset.sup (fun v => v.resPrime.val)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop ((K:ℝ)*D.z D.N))] with j hj
  rintro v ⟨m,hm⟩
  by_contra h
  have hk : v.resPrime.val ≤ K := Finset.le_sup (f := fun v : FinPlace E => v.resPrime.val)
    (hb.mem_toFinset.mpr h)
  have hle : (v.resPrime.val:ℝ) ≤ K := by exact_mod_cast hk
  have ht := (div_le_iff₀ (bandPos183 D le_rfl)).mp (resonantOuter183 D hm).1
  exact hj.not_ge ((le_mul_of_one_le_left (pow_pos (zero_lt_one.trans hr) j).le hr.le).trans
    (ht.trans (mul_le_mul_of_nonneg_right hle (bandPos183 D le_rfl).le)))

theorem action316 {Z : E} {q : ℕ} (hq : 0 < q) (hz : IsPrimitiveRoot Z q) :
    ∀ᶠ v : FinPlace E in cofinite, frob v Z = Z^(v.resPrime.val % q) := by
  have e : ∀ᶠ v : FinPlace E in cofinite, ∀ g : Gal(E/ℚ), ∀ i : Fin q,
      v.abv (g Z - Z^i.val) < 1 → g Z = Z^i.val := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    by_cases h : g Z = Z^i.val
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr h))]
      with v hv
    exact fun h' => (h'.ne hv).elim
  filter_upwards [e] with v hv
  have hh : v.abv (frob v Z - Z ^ v.resPrime.val) < 1 :=
    frob_spec v (⟨Z,hz.isIntegral hq⟩ : 𝓞 E)
  have he (p : ℕ) : Z^(p%q) = Z^p := by
    calc
      _ = Z^(p%q+q*(p/q)) := by rw [pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [← he] at hh
  exact hv (frob v) ⟨_,Nat.mod_lt _ hq⟩ hh

theorem band316 (D : Mesh) {ρ : ℝ} (hr : 1 < ρ) {Z : E} {q : ℕ}
    (hq : 0 < q) (hz : IsPrimitiveRoot Z q) :
    ∀ᶠ j : ℕ in atTop, ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      ∀ r : ℕ, r < q → frob v Z = Z^r → v.resPrime.val ≡ r [MOD q] := by
  filter_upwards [cofinal316 D hr (action316 hq hz)] with j hj
  intro v hv r hr' h
  change v.resPrime.val % q = r % q
  rw [Nat.mod_eq_of_lt hr']
  exact hz.pow_inj (Nat.mod_lt _ hq) hr' ((hj v hv).symm.trans h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cofinal316
#print axioms Erdos366.Skeleton.Neutral.action316
#print axioms Erdos366.Skeleton.Neutral.band316
