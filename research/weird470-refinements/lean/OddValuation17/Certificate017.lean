import OddValuation17.Certificate016

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk136 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 113 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 229 D) D)) (E (J 309 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk136 : (State.search 405769 512583 35 3).Closed :=
  checkCertificate_sound cert_chunk136 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk137 : Certificate := (E (J 17 (P (P (P (P (P (P (P (P (S (State.search 405769 512583 35 3) chunk136) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 831 D) D)) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 259 D) D)) (E (J 303 D) D)) D) D) (E (J 709 D) D)) D)) D)) D) D) (E (J 85 (P (P (P D D) (E (J 3695 D) D)) D)) (E (J 103 D) D))) D) (E (J 367 D) (E (J 12187 D) D)))) (E (J 17 (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) D) (E (J 89 D) D)) D) (E (J 435 D) D))) (E (J 17 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk137 : (State.power 2401 2801 13 2 3).Closed :=
  checkCertificate_sound cert_chunk137 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk138 : Certificate := (P (P (P (S (State.search 2401 2801 19 4) chunk130) (E (P (P (S (State.search 40817 50418 23 3) chunk131) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) (E (J 163 D) D))) D) D) (E (J 245 D) (E (J 275 D) D))) D) (E (J 465 D) (E (J 617 D) D))) (E (J 959 D) (E (J 2169 D) D)))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 175 D) D)) D) D) (E (J 261 D) D)) D) D) (E (J 685 D) D)) D)) (E (J 43 D) D)))) (E (S (State.search 693889 859907 19 3) chunk132) (E (P (P (P (P D D) (E (J 31 D) D)) D) (E (J 45 D) D)) D)))) D) (E (J 15 (P (P (P (P (P (P (S (State.search 31213 39214 29 3) chunk134) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 301 D) D)) (E (J 339 D) D)) D) (E (J 473 D) D)) D) D) (E (J 1509 D) D)) (E (J 8605 D) D))) (E (J 65 (P (P (P (P (P D D) (E (J 663 D) D)) (E (J 887 D) D)) D) (E (J 3353 D) D))) (E (J 65 D) D)))) D) (S (State.power 31213 39214 19 1 2) chunk135)) (E (J 429 D) D))) (S (State.power 2401 2801 13 2 3) chunk137)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk138 : (State.search 2401 2801 13 4).Closed :=
  checkCertificate_sound cert_chunk138 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk139 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 73 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 145 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 393 D) (E (J 477 D) D))) D) (E (P (P (P (P D D) D) (E (J 497 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk139 : (State.search 26411 33612 43 3).Closed :=
  checkCertificate_sound cert_chunk139 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk140 : Certificate := (P (P (P (S (State.search 26411 33612 43 3) chunk139) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 161 D) D)) (E (J 175 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 699 D) (E (J 1015 D) D))) D)) (E (J 45 (P (P (P (P D (E (J 311 D) D)) D) D) (E (J 1179 D) D))) D))) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 195 D) D)) D) D) (E (J 273 D) D)) (E (J 321 D) D)) D) D) (E (J 819 D) D)) D)) (E (J 51 (P (P (P D D) D) (E (J 1967 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk140 : (State.search 26411 33612 37 3).Closed :=
  checkCertificate_sound cert_chunk140 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk141 : Certificate := (P (P (P (P (S (State.search 26411 33612 37 3) chunk140) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 349 D) D)) D) (E (J 443 D) D)) D) D) (E (J 815 D) D)) (E (J 1183 D) D)) D) (E (J 63531 D) D))) (E (J 71 D) D))) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 259 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 413 D) D)) D) D) D) (E (J 665 D) D)) D) D) (E (J 1425 D) D)) D) (E (J 10081 D) D))) (E (J 85 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk141 : (State.search 26411 33612 29 3).Closed :=
  checkCertificate_sound cert_chunk141 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk142 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 97 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 167 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 245 D) D)) (E (J 283 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 249 D) D)) D) (E (J 315 D) D)) D) D) (E (J 581 D) D)) (E (J 853 D) D)) D)) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P D (E (J 245 D) D)) D) (E (J 289 D) D)) D) D) (E (J 409 D) D)) (E (J 485 D) D)) D) (E (J 815 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk142 : (State.search 290521 372533 43 3).Closed :=
  checkCertificate_sound cert_chunk142 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk143 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) (E (J 143 D) D))) (E (J 173 D) (E (J 215 D) D))) D) D) (E (J 25 (P (P (P (P D D) (E (J 163 D) D)) (E (J 251 D) D)) D)) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P D D) D) (E (J 187 D) D)) (E (J 317 D) D)) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk143 : (State.search 16807 19608 19 4).Closed :=
  checkCertificate_sound cert_chunk143 _ (by decide +kernel)

end OddValuation17
