namespace OddValuation17
/-- Gamma-coded positive integer and the unused high bits. -/
def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
def decodeAux (refs : List Certificate) : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux refs fuel (code / 4)
        let right := decodeAux refs fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux refs fuel (code / 8)
        let right := decodeAux refs fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux refs fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else
        let index := readPositive fuel (code / 16)
        (refs.getD (index.1-1) .done, index.2)

def decode (fuel code : ℕ) (refs : List Certificate) : Certificate × ℕ :=
  decodeAux refs fuel code
end OddValuation17
