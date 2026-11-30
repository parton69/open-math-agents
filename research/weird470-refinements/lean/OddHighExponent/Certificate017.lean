import OddHighExponent.Certificate016

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk136 : Certificate := (P (P (P (S (State.search 775 992 43 3) chunk135) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) (E (J 183 D) D))) D) D) (E (J 211 D) (E (J 217 D) D))) D) (E (J 241 D) (E (J 251 D) D))) D) D) (E (J 321 D) (E (J 341 D) D))) (E (J 365 D) (E (J 393 D) D))) D) (E (J 523 D) (E (J 591 D) D))) D) D) (E (J 2155 D) (E (J 5011 D) D)))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 753 D) D)) D) D)) D))) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 335 D) (E (J 349 D) D))) D) D) (E (J 459 D) (E (J 491 D) D))) D) (E (J 635 D) (E (J 705 D) D))) D) D) (E (J 1823 D) (E (J 2755 D) D))) (E (J 5969 D) D))) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 215 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 263 D) D)) (E (J 279 D) D)) D) (E (J 313 D) D)) D) D) D) (E (J 441 D) D)) D) D) (E (J 681 D) D)) D) (E (J 1157 D) D)) D) D)) (E (J 73 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk136 : (State.search 775 992 37 3).Closed :=
  checkCertificate_sound cert_chunk136 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk137 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) D)) D) (E (J 159 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 511 D) D)) D) D) (E (J 14513 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk137 : (State.search 24025 30783 47 3).Closed :=
  checkCertificate_sound cert_chunk137 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk138 : Certificate := (P (P (P (P (P (S (State.search 24025 30783 47 3) chunk137) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 205 D) D)) D) (E (J 235 D) D)) D) D) (E (J 311 D) D)) (E (J 351 D) D)) D) (E (J 497 D) D)) D) D) (E (J 1771 D) D)) (E (J 56167 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 577 D) D)) D) (E (J 1109 D) D)) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 507 D) D)) D) D) (E (J 855 D) D)) D) (E (J 1761 D) D)) D)) (E (J 79 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk138 : (State.search 24025 30783 37 3).Closed :=
  checkCertificate_sound cert_chunk138 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk139 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (J 81 D) D))) D) D) (E (P (P (P D (E (J 81 D) D)) D) D) D))) (E (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E D (E (J 85 D) D))) D) (E (J 89 D) (E (J 89 D) D))) D) D) (E (J 97 D) (E (J 99 D) D))) (E (J 101 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) (E (J 97 D) D))) D) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 113 D) (E (J 115 D) D))) (E (J 119 D) (E (J 121 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) (E (J 103 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 121 D) (E (J 123 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 141 D) (E (J 145 D) D))) D) D) (E (J 179 D) (E (J 187 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk139 : (State.search 725 930 59 3).Closed :=
  checkCertificate_sound cert_chunk139 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk140 : Certificate := (P (P (P (P (P (P (S (State.search 725 930 59 3) chunk139) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 125 D) (E (J 127 D) D))) D) (E (J 135 D) (E (J 137 D) D))) D) D) (E (J 157 D) (E (J 161 D) D))) (E (J 167 D) (E (J 173 D) D))) D) (E (J 193 D) (E (J 201 D) D))) D) D) (E (J 269 D) (E (J 289 D) D))) (E (J 315 D) (E (J 345 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 177 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 355 D) D)) D) D) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) (E (J 157 D) D))) D) D) (E (J 177 D) (E (J 181 D) D))) D) (E (J 199 D) (E (J 205 D) D))) D) D) (E (J 249 D) (E (J 261 D) D))) (E (J 275 D) (E (J 291 D) D))) D) (E (J 357 D) (E (J 387 D) D))) D) D) (E (J 737 D) (E (J 917 D) D))) (E (J 1237 D) (E (J 1901 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 313 D) D)) D) (E (J 423 D) D)) D) D) (E (J 1095 D) D)) (E (J 2735 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk140 : (State.search 725 930 47 3).Closed :=
  checkCertificate_sound cert_chunk140 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk141 : Certificate := (P (P (P (S (State.search 725 930 47 3) chunk140) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) (E (J 227 D) D))) D) D) (E (J 269 D) (E (J 281 D) D))) D) (E (J 321 D) (E (J 339 D) D))) D) D) (E (J 481 D) (E (J 529 D) D))) (E (J 591 D) (E (J 667 D) D))) D) (E (J 1157 D) (E (J 1549 D) D))) D)) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) (E (J 647 D) D)) (E (J 857 D) D)) D) (E (J 2975 D) D))) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 293 D) (E (J 305 D) D))) D) D) (E (J 385 D) (E (J 407 D) D))) D) (E (J 501 D) (E (J 545 D) D))) D) D) (E (J 1035 D) (E (J 1281 D) D))) (E (J 1707 D) (E (J 2565 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) D) D) D) D) (E (J 193 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 267 D) D)) D) D) D) (E (J 355 D) D)) D) D) (E (J 495 D) D)) D) (E (J 707 D) D)) D) D) (E (J 2595 D) D)) (E (J 208391 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk141 : (State.search 725 930 41 3).Closed :=
  checkCertificate_sound cert_chunk141 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk142 : Certificate := (P (P (P (P (P (S (State.search 725 930 41 3) chunk141) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 227 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 313 D) D)) D) (E (J 349 D) D)) (E (J 371 D) D)) D) (E (J 427 D) D)) (E (J 465 D) D)) D) (E (J 573 D) (E (J 609 D) D))) D) D) D) (E (J 1207 D) (E (J 1423 D) D))) D) D) (E (J 40477 D) D))) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 271 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 503 D) D)) D) (E (J 613 D) D)) (E (J 695 D) D)) D) (E (J 967 D) D)) D) D) D) (E (J 8575 D) D))) (E (J 87 D) D)))) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 295 D) D)) (E (J 297 D) D)) D) (E (J 301 D) D)) D) D) (E (J 309 D) D)) (E (J 311 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 329 D) D)) D) D) (E (J 339 D) D)) D) D) D) D) (E (J 359 D) D)) (E (J 363 D) D)) D) D) (E (J 379 D) D)) D) (E (J 389 D) D)) (E (J 395 D) D)) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 455 D) D)) D) D) D) D) D) (E (J 523 D) D)) (E (J 537 D) D)) D) (E (J 571 D) D)) (E (J 589 D) D)) D) D) D) D) (E (J 709 D) D)) (E (J 741 D) D)) D) D) (E (J 863 D) D)) D) D) (E (J 1051 D) D)) D) (E (J 1243 D) D)) D) D) (E (J 1751 D) D)) D) D) (E (J 3127 D) D)) (E (J 4319 D) D)) D) D)) (E (J 167 D) (E (J 169 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk142 : (State.search 725 930 31 3).Closed :=
  checkCertificate_sound cert_chunk142 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk143 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 191 D) D)) (E (J 207 D) D)) D) (E (J 249 D) D)) D) D) (E (J 389 D) D)) (E (J 495 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk143 : (State.search 21025 27001 51 3).Closed :=
  checkCertificate_sound cert_chunk143 _ (by decide +kernel)

end OddHighExponent
