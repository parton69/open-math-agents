import OddValuation17.Certificate086

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk696 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 207 D) D)) (E (J 235 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk696 : (State.search 105413 135072 53 3).Closed :=
  checkCertificate_sound cert_chunk696 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk697 : Certificate := (P (P (P (P (P (S (State.search 105413 135072 53 3) chunk696) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 257 D) D)) D) D) (E (J 409 D) D)) (E (J 525 D) D)) D) D) (E (J 68791 D) D))) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 315 D) D)) (E (J 359 D) D)) D) (E (J 511 D) D)) D) D) (E (J 1961 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk697 : (State.search 105413 135072 43 3).Closed :=
  checkCertificate_sound cert_chunk697 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk698 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (S (State.search 2849 3648 59 3) chunk692) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) (E (J 103 D) D))) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (J 121 D) (E (J 125 D) D))) (E (J 127 D) (E (J 131 D) D))) D) (E (J 143 D) (E (J 147 D) D))) D) D) (E (J 181 D) (E (J 189 D) D))) (E (J 201 D) (E (J 213 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 215 D) D)) D) D) D))) D) D) (S (State.power 2849 3648 47 1 2) chunk693)) D) (S (State.power 2849 3648 43 1 2) chunk694)) (S (State.power 2849 3648 41 1 2) chunk695)) D) (E (P (P (S (State.search 105413 135072 43 3) chunk697) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 223 D) D)) D) D) (E (J 271 D) D)) D) (E (J 323 D) D)) D) D) (E (J 485 D) D)) (E (J 597 D) D)) D) (E (J 1179 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk698 : (State.power 77 96 37 1 3).Closed :=
  checkCertificate_sound cert_chunk698 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk699 : Certificate := (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) (E (J 127 D) D))) D) D) (E (J 143 D) (E (J 147 D) D))) (E (J 151 D) (E (J 155 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk699 : (State.search 2387 3072 67 3).Closed :=
  checkCertificate_sound cert_chunk699 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk700 : Certificate := (P (P (P (P (S (State.search 2387 3072 67 3) chunk699) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) (E (J 143 D) D))) D) (E (J 153 D) (E (J 155 D) D))) D) D) (E (J 181 D) (E (J 187 D) D))) (E (J 193 D) (E (J 201 D) D))) D) (E (J 231 D) (E (J 243 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 189 D) D)) (E (J 205 D) D)) D) (E (J 247 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) (E (J 155 D) D))) D) (E (J 167 D) (E (J 171 D) D))) D) D) (E (J 201 D) (E (J 209 D) D))) (E (J 217 D) (E (J 227 D) D))) D) (E (J 265 D) (E (J 281 D) D))) D) D) (E (J 429 D) (E (J 485 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 489 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk700 : (State.search 2387 3072 59 3).Closed :=
  checkCertificate_sound cert_chunk700 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk701 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) (E (J 217 D) D))) D) (E (J 243 D) (E (J 251 D) D))) D) D) (E (J 323 D) (E (J 343 D) D))) (E (J 369 D) (E (J 397 D) D))) D) (E (J 531 D) (E (J 601 D) D))) D) D) (E (J 2283 D) (E (J 5761 D) D)))) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) (E (J 265 D) D)) D) D) (E (J 363 D) D)) (E (J 423 D) D)) D) (E (J 651 D) D)) D) D) (E (J 11285 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk701 : (State.power 2387 3072 53 1 2).Closed :=
  checkCertificate_sound cert_chunk701 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk702 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 315 D) (E (J 329 D) D))) D) D) (E (J 423 D) (E (J 451 D) D))) D) (E (J 569 D) (E (J 625 D) D))) D) D) (E (J 1367 D) (E (J 1829 D) D))) (E (J 2849 D) (E (J 6437 D) D)))) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 235 D) D)) (E (J 247 D) D)) D) (E (J 275 D) D)) D) D) D) (E (J 367 D) D)) D) D) (E (J 521 D) D)) D) (E (J 759 D) D)) D) D) (E (J 3467 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk702 : (State.power 2387 3072 47 1 2).Closed :=
  checkCertificate_sound cert_chunk702 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk703 : Certificate := (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 207 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 279 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) (E (J 813 D) (E (J 907 D) D))) D) D) (E (J 2353 D) (E (J 3553 D) D))) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 327 D) D)) D) (E (J 365 D) D)) (E (J 389 D) D)) D) (E (J 451 D) D)) (E (J 495 D) D)) D) (E (J 619 D) D)) D) D) D) (E (J 1429 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk703 : (State.power 2387 3072 43 1 2).Closed :=
  checkCertificate_sound cert_chunk703 _ (by decide +kernel)

end OddValuation17
