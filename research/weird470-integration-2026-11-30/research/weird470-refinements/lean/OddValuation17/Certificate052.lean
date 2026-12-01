import OddValuation17.Certificate051

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk416 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk416 : (State.search 171125 219492 53 3).Closed :=
  checkCertificate_sound cert_chunk416 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk417 : Certificate := (P (P (P (P (P (P (S (State.search 171125 219492 53 3) chunk416) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 173 D) D)) D) (E (J 195 D) D)) D) D) (E (J 243 D) D)) (E (J 269 D) D)) D) (E (J 345 D) D)) D) D) (E (J 691 D) D)) (E (J 1111 D) D)) D)) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 313 D) D)) D) D) (E (J 461 D) D)) (E (J 559 D) D)) D) (E (J 1045 D) D)) D) D)) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 207 D) D)) D) (E (J 227 D) D)) D) D) D) (E (J 287 D) D)) D) D) (E (J 371 D) D)) D) (E (J 479 D) D)) D) D) (E (J 945 D) D)) (E (J 1477 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk417 : (State.search 171125 219492 41 3).Closed :=
  checkCertificate_sound cert_chunk417 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk418 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) (E (J 185 D) D))) D) (E (P (P (P (P D D) (E (J 173 D) D)) (E (J 185 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk418 : (State.search 3875 4992 67 3).Closed :=
  checkCertificate_sound cert_chunk418 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk419 : Certificate := (P (P (P (P (S (State.search 3875 4992 67 3) chunk418) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) (E (J 229 D) D))) (E (J 241 D) (E (J 253 D) D))) D) (E (J 301 D) (E (J 323 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 189 D) D)) D) D) (E (J 235 D) D)) (E (J 257 D) D)) D) (E (J 327 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 177 D) D)) D) (E (J 199 D) D)) D) D) (E (J 251 D) (E (J 263 D) D))) (E (J 277 D) (E (J 293 D) D))) D) (E (J 361 D) (E (J 391 D) D))) D) D) (E (J 755 D) (E (J 943 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 211 D) D)) D) D) (E (J 271 D) D)) (E (J 301 D) D)) D) (E (J 401 D) D)) D) D) (E (J 961 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk419 : (State.search 3875 4992 59 3).Closed :=
  checkCertificate_sound cert_chunk419 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk420 : Certificate := (P (P (P (P (P (P (S (State.search 3875 4992 59 3) chunk419) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 319 D) D)) D) D) (E (J 477 D) (E (J 523 D) D))) (E (J 583 D) (E (J 659 D) D))) D) (E (J 1131 D) (E (J 1505 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 295 D) D)) D) (E (J 361 D) D)) D) D) (E (J 573 D) D)) (E (J 733 D) D)) D) (E (J 1871 D) D)) D)) D))) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 161 D) D)) (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 221 D) D)) D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 271 D) D)) (E (J 287 D) D)) D) (E (J 325 D) D)) D) D) D) (E (J 461 D) D)) D) D) (E (J 733 D) D)) D) (E (J 1317 D) (E (J 1665 D) D))) D) D)) (E (J 77 (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 581 D) D)) D) D) (E (J 1089 D) D)) D) (E (J 3167 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk420 : (State.search 3875 4992 47 3).Closed :=
  checkCertificate_sound cert_chunk420 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk421 : Certificate := (P (P (P (S (State.search 3875 4992 47 3) chunk420) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 385 D) D)) D) (E (J 441 D) D)) (E (J 475 D) D)) D) (E (J 575 D) D)) (E (J 645 D) D)) D) (E (J 873 D) D)) D) D) D) (E (J 4379 D) D))) (E (J 91 (P (P (P (P (P D (E (J 979 D) D)) D) (E (J 1621 D) D)) D) D)) D))) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 231 D) D)) D) (E (J 239 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 271 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 319 D) D)) (E (J 331 D) D)) D) D) (E (J 371 D) D)) D) (E (J 407 D) D)) D) D) D) D) D) D) (E (J 673 D) D)) D) (E (J 861 D) D)) (E (J 1009 D) D)) D) (E (J 1583 D) D)) (E (J 2265 D) D)) D) (E (J 26983 D) D))) (E (J 101 (P D (E (J 19569 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk421 : (State.search 3875 4992 41 3).Closed :=
  checkCertificate_sound cert_chunk421 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk422 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 259 D) D)) D) D) (E (J 267 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 281 D) D)) D) D) (E (J 291 D) D)) D) (E (J 297 D) D)) (E (J 301 D) D)) D) (E (J 307 D) D)) D) D) D) D) D) (E (J 333 D) D)) D) D) D) D) D) (E (J 369 D) D)) (E (J 375 D) D)) D) (E (J 391 D) D)) (E (J 399 D) D)) D) D) D) D) (E (J 451 D) D)) (E (J 465 D) D)) D) D) (E (J 509 D) D)) D) D) (E (J 571 D) D)) D) (E (J 621 D) D)) D) D) (E (J 727 D) D)) D) D) (E (J 891 D) D)) (E (J 967 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk422 : (State.search 143375 189696 143 2).Closed :=
  checkCertificate_sound cert_chunk422 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk423 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 283 D) D)) (E (J 319 D) D)) D) (E (J 433 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk423 : (State.search 120125 154908 61 3).Closed :=
  checkCertificate_sound cert_chunk423 _ (by decide +kernel)

end OddValuation17
