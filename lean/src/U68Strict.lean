import U68Master

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

variable {S : Type} [CommRing S] [Algebra (prism p).A S] [Module.Finite (prism p).A S]

theorem strict_factor {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (prism p).A M] [Module (prism p).A N]
    (f : M →ₗ[(prism p).A] N) (hs : Function.Surjective f)
    (hf : (LinearMap.ker f).FG) (hn : Nontrivial (LinearMap.ker f))
    {c : ℝ} (hc : Refined (prism p) M c) : lam p N < lam p M := by
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := sub_and_quot (prism p) hc _ hf
  have hr := refined_equiv (prism p) (LinearMap.quotKerEquivOfSurjective f hs) he
  have hadd := exact_add (prism p) (LinearMap.ker f).subtype f
    (Submodule.subtype_injective _) (Submodule.range_subtype _) hs hd hr
  change length (prism p) N * Real.log p.val < length (prism p) M * Real.log p.val
  rw [hadd]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ (refined_length_pos _ hd)) (log_pos p)

theorem strict_tower {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (f : M →ₗ[S] N) (hs : Function.Surjective f) (hf : (LinearMap.ker f).FG)
    (hn : Nontrivial (LinearMap.ker f))
    {c : ℝ} (hc : RRefined (prism p) (algebraMap (prism p).A S) M c) :
    aLength p S N < aLength p S M := by
  let _ : Module (prism p).A M := Module.compHom M (algebraMap (prism p).A S)
  let _ : Module (prism p).A N := Module.compHom N (algebraMap (prism p).A S)
  have : IsScalarTower (prism p).A S M :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower (prism p).A S N :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hg : (LinearMap.ker (f.restrictScalars (prism p).A)).FG := by
    rw [LinearMap.ker_restrictScalars]
    exact hf.restrictScalars
  exact strict_factor (f.restrictScalars (prism p).A) hs hg hn hc

theorem strict_quotient {I J : Ideal S} (h : I < J) (hg : J.FG)
    {c : ℝ} (hc : RRefined (prism p) (algebraMap (prism p).A S) (S ⧸ I) c) :
    aLength p S (S ⧸ J) < aLength p S (S ⧸ I) := by
  let f := Submodule.factor h.le
  have hk : LinearMap.ker f = Submodule.map I.mkQ J := by
    ext z
    obtain ⟨x,rfl⟩ := I.mkQ_surjective z
    rw [LinearMap.mem_ker,show f = Submodule.factor h.le by rfl,Submodule.factor_mk]
    constructor
    · intro hx
      exact ⟨x,(Submodule.Quotient.mk_eq_zero J).mp hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      rw [← Submodule.factor_mk h.le,← he,Submodule.factor_mk]
      exact (Submodule.Quotient.mk_eq_zero J).mpr hy
  have hg' : (LinearMap.ker f).FG := by rw [hk]; exact Submodule.FG.map I.mkQ hg
  have hn : Nontrivial (LinearMap.ker f) := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h.not_ge
    have hxg : I.mkQ x ∈ LinearMap.ker f := by
      change Submodule.factor h.le (I.mkQ x) = 0
      rw [Submodule.factor_mk]
      exact (Submodule.Quotient.mk_eq_zero J).mpr hx
    refine ⟨⟨⟨I.mkQ x,hxg⟩,0,fun he => hx' ?_⟩⟩
    exact (Submodule.Quotient.mk_eq_zero I).mp (congrArg Subtype.val he)
  exact strict_tower f (Submodule.factor_surjective h.le) hg' hn hc

end
end Erdos366.Jets
