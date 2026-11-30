import OddValuation17.Certificate186

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1496 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 177 D) D)) (E (J 189 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 217 D) D)) D)) D) (E (P (P (P (P D D) (E (J 265 D) D)) (E (J 295 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 247 D) D)) D)) D) (E (P (P (P (P D D) (E (J 311 D) D)) (E (J 351 D) D)) D) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P D (E (J 357 D) D)) D) D) (E (J 563 D) D)) (E (J 717 D) D)) D) (E (J 1771 D) D)) D)) D)) D)) D) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1496 : (State.search 77 96 49 5).Closed :=
  checkCertificate_sound cert_chunk1496 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1497 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) (E (J 271 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 447 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 411 D) D)) D) D) (E (J 711 D) D)) (E (J 977 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 593 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 531 D) D)) D) D) (E (J 1165 D) D)) (E (J 2093 D) D)) D) D)) D) D) (E (J 75 (P (P (P D D) (E (J 2275 D) D)) D)) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 827 D) D)) D) D) D)) (E (J 73 (P (P (P (P D D) (E (J 1207 D) D)) D) D)) D)) D) (E (J 79 (P (P D (E (J 1659 D) D)) D)) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1497 : (State.search 3619 4608 53 4).Closed :=
  checkCertificate_sound cert_chunk1497 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1498 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 573 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 587 D) D)) D) D) D)) (E (P (P (P (P D (E (J 755 D) D)) D) D) (E (J 3363 D) D)) D)) D) (E (J 75 (P (P (P D D) (E (J 2019 D) D)) D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 863 D) D)) D) D) D)) (E (J 73 (P (P (P (P D D) (E (J 1285 D) D)) D) D)) D)) D) (E (J 79 (P D D)) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1498 : (State.search 3311 4224 53 4).Closed :=
  checkCertificate_sound cert_chunk1498 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1499 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 1575 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 75 (P (P D (E (J 1675 D) D)) D)) D)) (E (J 77 (P (P D D) (E (J 4625 D) D))) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 (P (P D D) (E (J 19917 D) D))) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1499 : (State.search 3157 4032 53 4).Closed :=
  checkCertificate_sound cert_chunk1499 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1500 : Certificate := (P (P (P (P (S (State.search 77 96 49 5) chunk1496) (E (P (P (S (State.search 3619 4608 53 4) chunk1497) D) D) D)) D) (E (P (P (P (P (S (State.search 3311 4224 53 4) chunk1498) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 157 D) D)) D) D) (E (J 225 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (S (State.search 3157 4032 53 4) chunk1499) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 301 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) (E (J 733 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1500 : (State.search 77 96 41 5).Closed :=
  checkCertificate_sound cert_chunk1500 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1501 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 77 (P D (E (J 3329 D) D))) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1501 : (State.search 2849 3648 49 4).Closed :=
  checkCertificate_sound cert_chunk1501 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1502 : Certificate := (P (P (P (S (State.search 77 96 41 5) chunk1500) D) (E (P (P (P (P (P (S (State.search 2849 3648 49 4) chunk1501) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 215 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1377 D) D))) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 257 D) D)) (E (J 285 D) D)) D) (E (J 373 D) D)) D) D) (E (J 817 D) D)) (E (J 1481 D) D)) D)) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 225 D) D)) D) (E (J 263 D) D)) D) D) (E (J 359 D) D)) (E (J 417 D) D)) D) (E (J 641 D) D)) D) D) (E (J 8849 D) D))) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1502 : (State.search 77 96 35 5).Closed :=
  checkCertificate_sound cert_chunk1502 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1503 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 107 D) D)) D) D) D)) (E (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) (E (J 193 D) D)) D) (E (J 231 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 217 D) D)) D) (E (J 263 D) D)) D) D) (E (J 429 D) D)) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 367 D) D)) D) (E (J 529 D) D)) D) D) (E (J 2281 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1503 : (State.search 2387 3072 53 4).Closed :=
  checkCertificate_sound cert_chunk1503 _ (by decide +kernel)

end OddValuation17
