import OddHighExponent.Certificate050

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk408 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 5185 6696 67 3) chunk406) D) D) D)) (E (P (P (P (S (State.search 5015 6480 67 3) chunk407) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 317 D) D)) D) (E (J 391 D) D)) D) D) (E (J 653 D) D)) (E (J 871 D) D)) D) (E (J 3131 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk408 : (State.search 85 108 59 4).Closed :=
  checkCertificate_sound cert_chunk408 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk409 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 105 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 211 D) D)) D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 339 D) D)) D) D) (E (J 521 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk409 : (State.search 4505 5832 71 3).Closed :=
  checkCertificate_sound cert_chunk409 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk410 : Certificate := (P (P (P (P (P (P (S (State.search 4505 5832 71 3) chunk409) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 141 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) (E (J 205 (P D D)) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 473 D) D)) D) D) (E (J 917 D) D)) (E (J 1411 D) D)) D) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) D) D) (E (J 163 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 333 D) D)) D) D) D) (E (J 481 D) D)) D) D) (E (J 785 D) D)) D) (E (J 1491 D) D)) D) D)) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 183 D) D)) D) D) (E (J 195 D) D)) D) (E (J 205 D) D)) D) D) D) D) D) D) (E (J 257 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 329 D) D)) (E (J 351 D) D)) D) (E (J 409 D) D)) D) D) D) (E (J 653 D) D)) D) D) (E (J 1375 D) D)) D) (E (J 8059 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk410 : (State.search 4505 5832 59 3).Closed :=
  checkCertificate_sound cert_chunk410 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk411 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 293 D) D)) D) D) (E (J 385 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk411 : (State.search 3995 5184 79 3).Closed :=
  checkCertificate_sound cert_chunk411 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk412 : Certificate := (P (P (P (P (P (P (S (State.search 3995 5184 79 3) chunk411) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 271 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1037 D) D)) D) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) D) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) (E (J 211 D) D)) D) (E (J 223 D) D)) D) D) D) D) D) D) (E (J 283 D) D)) D) (E (J 311 D) D)) (E (J 329 D) D)) D) (E (J 373 D) D)) (E (J 403 D) D)) D) (E (J 481 D) D)) D) D) D) (E (J 861 D) D)) D) D) (E (J 2797 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk412 : (State.search 3995 5184 67 3).Closed :=
  checkCertificate_sound cert_chunk412 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk413 : Certificate := (P (P (P (P (S (State.search 3995 5184 67 3) chunk412) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 277 D) D)) D) D) (E (J 305 D) D)) D) (E (J 327 D) D)) D) D) D) D) D) D) (E (J 481 D) D)) D) (E (J 569 D) D)) (E (J 631 D) D)) D) (E (J 815 D) D)) (E (J 965 D) D)) D) (E (J 1583 D) D)) D) D)) D)) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 267 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 325 D) D)) D) D) (E (J 365 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 653 D) D)) D) (E (J 827 D) D)) (E (J 961 D) D)) D) (E (J 1471 D) D)) (E (J 2043 D) D)) D) (E (J 11753 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk413 : (State.search 3995 5184 59 3).Closed :=
  checkCertificate_sound cert_chunk413 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk414 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) D) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 155 D) D)) D) (E (J 161 D) D)) D) D) D) D) D) D) (E (J 191 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 239 D) D)) D) (E (J 263 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk414 : (State.search 3655 4752 89 3).Closed :=
  checkCertificate_sound cert_chunk414 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk415 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 3655 4752 89 3) chunk414) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 485 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 421 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 1521 D) D)) D) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 433 D) D)) D) (E (J 513 D) D)) (E (J 569 D) D)) D) (E (J 741 D) D)) D) D) D) (E (J 2305 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk415 : (State.search 3655 4752 73 3).Closed :=
  checkCertificate_sound cert_chunk415 _ (by decide +kernel)

end OddHighExponent
