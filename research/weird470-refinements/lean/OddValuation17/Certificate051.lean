import OddValuation17.Certificate050

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk408 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) (E (J 209 D) D)) D) D) (E (J 347 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk408 : (State.search 231125 295308 47 3).Closed :=
  checkCertificate_sound cert_chunk408 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk409 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 69 D) (E (J 71 D) D))) (E (P (P (P D D) D) (E (J 71 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) D))) D) D) (S (State.power 125 156 47 1 3) chunk406)) D) (E (P (P (P (P (S (State.search 5375 6864 53 3) chunk407) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) (E (J 119 D) D))) (E (J 123 D) (E (J 125 D) D))) D) (E (J 137 D) (E (J 141 D) D))) D) D) (E (J 171 D) (E (J 179 D) D))) (E (J 189 D) (E (J 199 D) D))) D) D) (E (J 293 D) (E (J 327 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 205 D) D)) D) D) (E (J 337 D) D)) D) D) D))) D) (E (P (S (State.search 231125 295308 47 3) chunk408) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk409 : (State.search 125 156 43 4).Closed :=
  checkCertificate_sound cert_chunk409 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk410 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 111 D) (E (J 115 D) D))) (E (P (P (P (P (P (P (P D (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) (E (J 109 D) D))) D) (E (J 117 D) (E (J 119 D) D))) D) D) (E (J 141 D) (E (J 147 D) D))) (E (J 153 D) (E (J 159 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 161 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk410 : (State.search 5125 6552 53 3).Closed :=
  checkCertificate_sound cert_chunk410 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk411 : Certificate := (P (P (P (P (P (S (State.search 5125 6552 53 3) chunk410) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) (E (J 139 D) D))) (E (J 143 D) (E (J 147 D) D))) D) (E (J 161 D) (E (J 167 D) D))) D) D) (E (J 211 D) (E (J 223 D) D))) (E (J 239 D) (E (J 255 D) D))) D) D) (E (J 435 D) (E (J 513 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) (E (J 233 D) D)) (E (J 267 D) D)) D) D) (E (J 539 D) D)) D) D) D))) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) (E (J 189 D) D))) (E (J 197 D) (E (J 205 D) D))) D) (E (J 235 D) (E (J 249 D) D))) D) D) (E (J 357 D) (E (J 395 D) D))) (E (J 445 D) (E (J 509 D) D))) D) D) (E (J 2773 D) (E (J 88791 D) D)))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) (E (J 167 D) D)) D) D) (E (J 203 D) D)) (E (J 219 D) D)) D) (E (J 269 D) D)) D) D) (E (J 441 D) D)) (E (J 581 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk411 : (State.search 5125 6552 43 3).Closed :=
  checkCertificate_sound cert_chunk411 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk412 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 (P D D)) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) (E (J 155 D) D)) D) (E (J 179 D) D)) D) D) (E (J 241 D) D)) (E (J 277 D) D)) D) D) (E (J 583 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk412 : (State.search 210125 268788 47 3).Closed :=
  checkCertificate_sound cert_chunk412 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk413 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) (E (J 111 D) D))) D) (E (J 119 D) (E (J 121 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) (E (J 117 D) D))) D) (E (J 127 D) (E (J 131 D) D))) D) D) (E (J 155 D) (E (J 163 D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk413 : (State.search 4625 5928 59 3).Closed :=
  checkCertificate_sound cert_chunk413 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk414 : Certificate := (P (P (P (P (P (P (S (State.search 4625 5928 59 3) chunk413) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) (E (J 143 D) D))) (E (J 147 D) (E (J 151 D) D))) D) (E (J 167 D) (E (J 173 D) D))) D) D) (E (J 221 D) (E (J 235 D) D))) (E (J 251 D) (E (J 271 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) (E (J 155 D) D)) D) (E (J 177 D) D)) D) D) (E (J 239 D) D)) (E (J 275 D) D)) D) D) D))) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) (E (J 215 D) D))) (E (J 225 D) (E (J 235 D) D))) D) (E (J 277 D) (E (J 295 D) D))) D) D) (E (J 463 D) (E (J 527 D) D))) (E (J 621 D) (E (J 753 D) D))) D) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 315 D) D)) D) D) (E (J 583 D) D)) (E (J 855 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk414 : (State.search 4625 5928 47 3).Closed :=
  checkCertificate_sound cert_chunk414 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk415 : Certificate := (P (P (P (S (State.search 4625 5928 47 3) chunk414) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 255 D) D)) D) D) (E (J 347 D) (E (J 371 D) D))) (E (J 401 D) (E (J 435 D) D))) D) (E (J 599 D) (E (J 691 D) D))) D) D) (E (J 4513 D) D))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 209 D) D)) D) D) (E (J 251 D) D)) D) (E (J 295 D) D)) D) D) (E (J 425 D) D)) (E (J 507 D) D)) D) (E (J 877 D) D)) D) D)) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) D) D) D) (E (J 237 D) D)) D) D) (E (J 293 D) D)) D) (E (J 357 D) D)) D) D) (E (J 565 D) (E (J 631 D) D))) (E (J 721 D) (E (J 839 D) D))) D) (E (J 1789 D) (E (J 2945 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 219 D) D)) D) D) D) (E (J 275 D) D)) D) D) (E (J 355 D) D)) D) (E (J 451 D) D)) D) D) (E (J 841 D) D)) (E (J 1239 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk415 : (State.search 4625 5928 41 3).Closed :=
  checkCertificate_sound cert_chunk415 _ (by decide +kernel)

end OddValuation17
