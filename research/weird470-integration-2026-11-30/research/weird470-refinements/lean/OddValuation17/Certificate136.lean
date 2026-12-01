import OddValuation17.Certificate135

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1088 : Certificate := (P (P (P (P (S (State.search 4505 5832 79 3) chunk1087) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 211 D) D)) D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 339 D) D)) D) D) (E (J 521 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1088 : (State.search 4505 5832 71 3).Closed :=
  checkCertificate_sound cert_chunk1088 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1089 : Certificate := (P (P (P (P (P (S (State.search 4505 5832 71 3) chunk1088) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 141 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) (E (J 205 (P D D)) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 473 D) D)) D) D) (E (J 917 D) D)) (E (J 1411 D) D)) D) (E (P (P D (E (J 2043 D) D)) D) D))) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) D) D) (E (J 163 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 333 D) D)) D) D) D) (E (J 481 D) D)) D) D) (E (J 785 D) D)) D) (E (J 1491 D) D)) D) D)) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1089 : (State.search 4505 5832 61 3).Closed :=
  checkCertificate_sound cert_chunk1089 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1090 : Certificate := (E (P (P (P (S (State.search 4505 5832 61 3) chunk1089) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 183 D) D)) D) D) (E (J 195 D) D)) D) (E (J 205 D) D)) D) D) D) D) D) D) (E (J 257 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 329 D) D)) (E (J 351 D) D)) D) (E (J 409 D) D)) D) D) D) (E (J 653 D) D)) D) D) (E (J 1375 D) D)) D) (E (J 8059 D) D))) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 637 D) D)) D)) D) (E (J 69 (P (P (P (P D D) D) (E (J 1351 D) D)) (E (J 2783 D) D))) D)) D) D) (E (J 77 (P D (E (J 3111 D) D))) D)) (E (J 79 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1090 : (State.power 85 108 53 1 3).Closed :=
  checkCertificate_sound cert_chunk1090 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1091 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1091 : (State.search 3995 5184 83 3).Closed :=
  checkCertificate_sound cert_chunk1091 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1092 : Certificate := (P (P (P (P (P (S (State.search 3995 5184 83 3) chunk1091) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 293 D) D)) D) D) (E (J 385 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 271 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1037 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1092 : (State.search 3995 5184 73 3).Closed :=
  checkCertificate_sound cert_chunk1092 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1093 : Certificate := (P (P (P (S (State.search 3995 5184 73 3) chunk1092) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) D) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) (E (J 211 D) D)) D) (E (J 223 D) D)) D) D) D) D) D) D) (E (J 283 D) D)) D) (E (J 311 D) D)) (E (J 329 D) D)) D) (E (J 373 D) D)) (E (J 403 D) D)) D) (E (J 481 D) D)) D) D) D) (E (J 861 D) D)) D) D) (E (J 2797 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1093 : (State.search 3995 5184 67 3).Closed :=
  checkCertificate_sound cert_chunk1093 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1094 : Certificate := (P (P (P (P (S (State.search 3995 5184 67 3) chunk1093) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 277 D) D)) D) D) (E (J 305 D) D)) D) (E (J 327 D) D)) D) D) D) D) D) D) (E (J 481 D) D)) D) (E (J 569 D) D)) (E (J 631 D) D)) D) (E (J 815 D) D)) (E (J 965 D) D)) D) (E (J 1583 D) D)) D) D)) (E (J 93 D) D))) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 267 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 325 D) D)) D) D) (E (J 365 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 653 D) D)) D) (E (J 827 D) D)) (E (J 961 D) D)) D) (E (J 1471 D) D)) (E (J 2043 D) D)) D) (E (J 11753 D) D))) (E (J 97 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1094 : (State.search 3995 5184 59 3).Closed :=
  checkCertificate_sound cert_chunk1094 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1095 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 239 D) D)) D) (E (J 243 D) D)) (E (J 245 D) D)) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 267 D) D)) D) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) (E (J 303 D) D)) (E (J 309 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 347 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 401 D) D)) D) (E (J 427 D) D)) D) D) (E (J 475 D) D)) D) D) (E (J 539 D) D)) (E (J 565 D) D)) D) D) D) D) (E (J 775 D) D)) (E (J 845 D) D)) D) D) (E (J 1173 D) D)) D) (E (J 1629 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1095 : (State.search 211735 279936 121 2).Closed :=
  checkCertificate_sound cert_chunk1095 _ (by decide +kernel)

end OddValuation17
