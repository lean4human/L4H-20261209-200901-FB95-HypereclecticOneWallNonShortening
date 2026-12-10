-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.SpinChains.HypereclecticNonShortening

open D5.S3.Quantum.SpinChains.HypereclecticNonShortening (W H restrict result)

/-- Including the codomain in the ambient module preserves the image dimension. -/
private theorem hypereclecticRangeFinrank {U V : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (T : Submodule ℚ V) (f : U →ₗ[ℚ] T) :
    Module.finrank ℚ (LinearMap.range (T.subtype.comp f)) =
      Module.finrank ℚ (LinearMap.range f) := by
  let inclusion : LinearMap.range f →ₗ[ℚ] LinearMap.range (T.subtype.comp f) :=
    (T.subtype.comp (LinearMap.range f).subtype).codRestrict _ (fun y => by
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.property
      exact LinearMap.mem_range.mpr ⟨x, congrArg T.subtype hx⟩)
  have bijective : Function.Bijective inclusion := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.val_injective
      exact congrArg (fun z : LinearMap.range (T.subtype.comp f) => (z : V)) hxy
    · intro y
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.property
      refine ⟨⟨f x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      exact hx
  exact (LinearEquiv.ofBijective inclusion bijective).finrank_eq.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro L M hM hML S k hk
  change Module.finrank ℚ (LinearMap.range ((H L M ^ k).comp (W L M S).subtype)) =
    min (Module.finrank ℚ (W L M S)) (Module.finrank ℚ (W L M (S - k)))
  have hcomp : (H L M ^ k).comp (W L M S).subtype =
      (W L M (S - k)).subtype.comp (restrict L M S k) :=
    LinearMap.ext fun _ => rfl
  rw [hcomp, hypereclecticRangeFinrank]
  exact result L M hM hML S k hk
