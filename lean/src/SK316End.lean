import SK316Root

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


open Global366.Mark24 Read366
variable {A : ℤ} {Z u : E}

omit [IsGalois ℚ E] in
theorem recover316 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hy : y ≠ 0) (f g : Gal(E/ℚ)) (he : g x * f y = g y * f x) :
    f Z = g Z := by
  have h : f (x/y) = g (x/y) := by
    rw [map_div₀,map_div₀,div_eq_div_iff ((map_ne_zero f).mpr hy)
      ((map_ne_zero g).mpr hy)]
    rw [mul_comm]
    exact he.symm
  rw [ha] at h
  refine (ratio_unique hA (Z:=f Z) (W:=g Z) (u:=f u) (v:=g u) ?_ ?_ ?_ ?_ ?_).1
  · simpa using congrArg f hz
  · simpa using congrArg g hz
  · simpa [FullPoly,map_ofNat] using congrArg f hu
  · simpa [FullPoly,map_ofNat] using congrArg g hu
  · simpa using h

omit [IsGalois ℚ E] in
theorem pair316 (hz : Z^2+Z+1=0) (g : Gal(E/ℚ)) :
    g Z = Z^1 ∨ g Z = Z^2 := by
  have hg : (g Z)^2+g Z+1=0 := by simpa using congrArg g hz
  rw [pow_one]
  apply or_iff_not_imp_left.mpr
  intro h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (g Z-Z)*(g Z-Z^2)=0 from ?_)).resolve_left (sub_ne_zero.mpr h)
  linear_combination hg + (Z-1-g Z)*hz

omit [IsGalois ℚ E] in
theorem primitive316 (hz : Z^2+Z+1=0) : IsPrimitiveRoot Z 3 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three
  · apply (Polynomial.mem_nthRootsFinset (by decide : 0 < 3) (1:E)).mpr
    linear_combination (Z-1)*hz
  · rintro rfl
    norm_num at hz

open Erdos366.Skeleton.ShortRows
theorem match316 (D : Mesh) (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hy : y ≠ 0) {ρ : ℝ} (hr : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ), ∃ r : ℕ, (r=1 ∨ r=2) ∧
      ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      g x * frob v y = g y * frob v x → v.resPrime.val ≡ r [MOD 3] := by
  filter_upwards [band316 D hr (by decide : 0 < 3) (primitive316 hz)] with j hj
  intro g
  rcases pair316 hz g with e|e
  · exact ⟨1,Or.inl rfl,fun v hv h => hj v hv _ (by decide : 1 < 3)
      ((recover316 hA hz hu ha hy _ _ h).trans e)⟩
  · exact ⟨2,Or.inr rfl,fun v hv h => hj v hv _ (by decide : 2 < 3)
      ((recover316 hA hz hu ha hy _ _ h).trans e)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover316
#print axioms Erdos366.Skeleton.Neutral.pair316
#print axioms Erdos366.Skeleton.Neutral.primitive316
#print axioms Erdos366.Skeleton.Neutral.match316
