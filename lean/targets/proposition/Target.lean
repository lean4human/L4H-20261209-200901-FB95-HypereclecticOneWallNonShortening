import Mathlib

open scoped BigOperators

/-- A Boolean word encodes the letters before the fixed final wall. `true` denotes 2. -/
def OneWallHypereclectic.twos {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if w i then 1 else 0

/-- The level counts the pairs in which a 2 precedes a 1. -/
def OneWallHypereclectic.level {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j ∧ w i = true ∧ w j = false then 1 else 0

def OneWallHypereclectic.sector (L M : ℕ) : Set (Fin (L - 1) → Bool) :=
  {w | OneWallHypereclectic.twos w = M - 1}

/-- The level space is spanned by the elementary word basis vectors in the sector. -/
def OneWallHypereclectic.W (L M S : ℕ) : Submodule ℚ ((Fin (L - 1) → Bool) → ℚ) :=
  Submodule.span ℚ ((Pi.basisFun ℚ (Fin (L - 1) → Bool)) ''
    {w | w ∈ OneWallHypereclectic.sector L M ∧ OneWallHypereclectic.level w = S})

/-- At a target word with 12 on the bond, take the coordinate of its 21 predecessor. -/
private def OneWallHypereclectic.localH {N : ℕ} (a b : Fin N) :
    Module.End ℚ ((Fin N → Bool) → ℚ) := by
  exact {
    toFun v w :=
      if w a = false ∧ w b = true then
        v (((Equiv.swap a b).arrowCongr (Equiv.refl Bool)) w)
      else 0
    map_add' v u := by
      ext w
      by_cases hc : w a = false ∧ w b = true <;> simp [hc]
    map_smul' c v := by
      ext w
      by_cases hc : w a = false ∧ w b = true <;> simp [hc]
  }

private def OneWallHypereclectic.Hbin (N : ℕ) : Module.End ℚ ((Fin N → Bool) → ℚ) :=
  ∑ p : Fin (N - 1),
    OneWallHypereclectic.localH (⟨p, by omega⟩ : Fin N) (⟨(p : ℕ) + 1, by omega⟩ : Fin N)

/-- Sum the unit-coefficient adjacent moves on the sites before the wall. -/
def OneWallHypereclectic.H (L _M : ℕ) : Module.End ℚ ((Fin (L - 1) → Bool) → ℚ) :=
  OneWallHypereclectic.Hbin (L - 1)

/-- Ahn–Corcoran–Staudacher, arXiv:2112.04506v1, Appendix A, Eq. (A.4). -/
def wishpool_target_prop : Prop :=
  ∀ L M : ℕ, 1 ≤ M → M ≤ L → ∀ S k : ℕ, k ≤ S →
    Module.finrank ℚ (LinearMap.range
      ((OneWallHypereclectic.H L M ^ k).comp (OneWallHypereclectic.W L M S).subtype)) =
      min (Module.finrank ℚ (OneWallHypereclectic.W L M S))
        (Module.finrank ℚ (OneWallHypereclectic.W L M (S - k)))
