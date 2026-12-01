import OddCofactor15.Certificate001
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk16 : Certificate := (P (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (P (P D D) (E (J 51 D) D)) D))) D) (E (P (P (P (P (P D (E (J 51 D) (E (J 53 D) D))) D) (E (J 57 D) (E (J 59 D) D))) (E (J 61 D) (E (J 63 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 81 D) (E (J 83 D) D))) (E (J 89 D) (E (J 93 D) D))) D) (E (J 115 D) (E (J 125 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (P (P (P (P D D) (E (J 129 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : (State.search 77 96 31 3).Closed :=
  checkCertificate_sound cert_chunk16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk17 : Certificate := (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 129 D) (E (J 133 D) D))) D) D) (E (J 169 D) (E (J 181 D) D))) D) D) (E (J 283 D) (E (J 323 D) D))) D) (E (J 629 D) (E (J 941 D) D))) (E (J 2073 D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 583 D) D)) D)) (E (J 43 (P (P (P (P (P D (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : (State.power 77 96 23 1 2).Closed :=
  checkCertificate_sound cert_chunk17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk18 : Certificate := (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) (E (J 169 D) D))) D) (E (J 179 D) (E (J 181 D) D))) D) D) D) (E (J 213 D) (E (J 219 D) D))) D) D) (E (J 257 D) (E (J 267 D) D))) D) (E (J 305 D) (E (J 321 D) D))) D) D) (E (J 445 D) (E (J 487 D) D))) (E (J 537 D) (E (J 601 D) D))) D) (E (J 969 D) (E (J 1231 D) D))) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 489 D) D)) D) D) (E (J 805 D) D)) D) (E (J 1565 D) D)) D)) (E (J 75 D) (E (J 75 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : (State.power 77 96 19 1 2).Closed :=
  checkCertificate_sound cert_chunk18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk19 : Certificate := (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) (E (J 259 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 369 D) D)) D) D) (E (J 421 D) D)) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 853 (P D D)) D)) D) (E (J 1179 D) D)) (E (J 1473 D) D)) D) (E (J 3133 D) (E (J 4431 D) D))) (E (J 7771 D) (E (J 31647 D) D)))) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 667 D) D)) D) D) D) D) (E (J 827 D) D)) (E (J 871 D) D)) D) D) (E (J 1047 D) D)) D) D) (E (J 1337 D) D)) D) (E (J 1661 D) D)) D) D) (E (J 2709 D) D)) D) D) (E (J 8501 D) D)) (E (J 34101 D) D))) (E (J 151 D) (E (J 151 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : (State.power 77 96 17 1 2).Closed :=
  checkCertificate_sound cert_chunk19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk20 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (P D D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) (E (J 83 D) D))) (E (P (P (P D (E (J 71 D) D)) D) (E (J 83 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 101 D) (E (J 105 D) D))) (E (J 113 D) (E (J 121 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 147 D) (E (J 157 D) D))) D) (E (J 205 D) (E (J 231 D) D))) (E (J 267 D) (E (J 315 D) D))) D) (E (J 851 D) (E (J 2153 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) D)) (E (J 365 D) D)) D) (E (J 5963 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : (State.search 847 1064 31 3).Closed :=
  checkCertificate_sound cert_chunk20 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk21 : Certificate := (P (P (P (P (S (State.search 847 1064 31 3) chunk20) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 113 D) D)) D) D) (E (J 143 D) D)) D) D) (E (J 215 D) (E (J 237 D) D))) D) (E (J 369 D) (E (J 459 D) D))) (E (J 627 D) (E (J 987 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 287 D) D)) D) (E (J 643 D) D)) (E (J 2251 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 197 D) D)) D) (E (J 225 D) D)) D) D) (E (J 291 D) D)) (E (J 327 D) D)) D) (E (J 451 D) D)) D) D) (E (J 1295 D) D)) (E (J 4435 D) D))) (E (J 65 (P (P D D) (E (J 2453 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : (State.search 847 1064 23 3).Closed :=
  checkCertificate_sound cert_chunk21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk22 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) (E (J 327 D) D)) D) (E (J 2033 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : (State.search 9317 11712 31 3).Closed :=
  checkCertificate_sound cert_chunk22 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk23 : Certificate := (E (J 15 (P (P (P (P (P (P (P (S (State.search 9317 11712 31 3) chunk22) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 157 D) D)) D) D) (E (J 253 D) D)) D) (E (J 495 D) D)) (E (J 1099 D) D))) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) (E (J 265 D) D)) D) D) (E (J 363 D) D)) (E (J 423 D) D)) D) (E (J 651 D) D)) D) D) (E (J 11269 D) D))) (E (J 67 D) D))) D) (E (J 129 D) (E (J 199 D) D))) (E (J 569 D) D))) (E (J 15 (P (P (P (P (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 39 D) D)) D) D) (E (J 59 D) D)) D) (E (J 131 D) D)) (E (J 591 D) D))) (E (J 15 (P D (E (J 593 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : (State.power 7 8 11 3 3).Closed :=
  checkCertificate_sound cert_chunk23 _ (by decide +kernel)

end OddCofactor15
